"""Unroll stage: inline single-use theorems into their only user as local `have` blocks.

A theorem T is a candidate when, in the declaration graph read from the built environment,
exactly one declaration U uses it, U is a theorem, T does not occur in U's statement, and U uses
T at one universe instantiation only (--levels; a local `have` cannot be universe polymorphic,
and the failure is not an error at the `have` but a unification elsewhere that never finishes).
`theorem T binders : type := body` becomes `have T binders : type := body`, placed at the start
of U's proof (U's proof is turned into a tactic block if it was a term). Section `variable`s that
T's signature mentions are copied in front of its binders, so the local statement is as general
as the original. Inlining is nested: if T's own single-use lemmas were inlined into T, they move
with it.

The heartbeat limit counts a whole declaration, so a declaration that absorbs lemmas is given
the sum of the limits its parts had (`set_option maxHeartbeats N in` in front of it).

Not every inline survives elaboration (universe levels, name resolution, tactics that behave
differently in the larger context). The script therefore loops: build, attribute each error to
the innermost inlined lemma covering the error line, undo that inline, rebuild, until the file
compiles. On a timeout the limit of the enclosing declaration is doubled, up to --max-factor
times the summed limit; beyond that its heaviest inlined lemma is moved back out.

With --clear-context the proof of every inlined lemma starts with `clear * - <its binders>`: it
then runs in the context it was written for, not in the user's (the user's hypotheses and the
lemmas inlined before it), which tactics that read the whole context would otherwise see. A term
proof becomes `by clear …; exact term` for this.

Usage:
  python3 -I unroll.py FILE.lean DEPGRAPH.jsonl --headlines NAME[,NAME...] --build "CMD" \
      [--levels LEVELS.jsonl] [--clear-context] [--max-rounds 30] [--report OUT.json]
      [--skip NAME,...] [--seed EARLIER_REPORT.json] [--max-factor 8] [--retry] [--dry-run]
A run that stops at the round limit writes its report too; --seed continues from it.
FILE.lean is rewritten in place (keep it under version control). CMD must build the file and
print Lean diagnostics as `...FILE.lean:LINE:COL: error: ...` on stdout or stderr.
"""
import argparse
import json
import os
import re
import subprocess
import sys

OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
KEYWORD = re.compile(r"(?:(?:private|protected|noncomputable|nonrec)\s+)*(theorem|lemma)\s+(\S+)")


def mask(src):
    """Replace comments and string literals by spaces (newlines kept), so that structure can be
    scanned by position. Nested block comments are handled."""
    out, i, n = list(src), 0, len(src)
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != "\n":
                    out[k] = " "
            i = j + 1
        else:
            i += 1
    return "".join(out)


def sig_end(masked, start=0):
    """Offset of the first `:=` at bracket depth 0 at or after `start`, or -1 (also -1 when a
    top-level `|` alternative comes first: pattern-matching definitions are left alone)."""
    depth, i, n = 0, start, len(masked)
    while i < n:
        c = masked[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and masked.startswith(":=", i):
            return i
        elif depth == 0 and c == "|" and masked[i - 1] == "\n":
            return -1
        i += 1
    return -1


def indent_of(line):
    return len(line) - len(line.lstrip(" "))


def shift(text, k):
    pad = " " * k
    return "\n".join((pad + l) if l.strip() else l for l in text.split("\n"))


class Decl:
    def __init__(self, row, lines):
        self.name, self.kind = row["name"], row["kind"]
        self.l0, self.l1 = row["line0"], row["line1"]          # 1-based, inclusive
        self.uses, self.type_uses = row["uses"], row["typeUses"]
        self.text = "\n".join(lines[self.l0 - 1:self.l1])
        self.children = []        # inlined lemma names, in source order
        self.heartbeats = None    # limit to write in front of the declaration (None: leave as is)
        self.hb_factor = 1        # doubled when the summed budget of the parts is not enough
        # `X in` lines above the declaration belong to it but are outside its range. Blank lines may
        # separate them from the declaration (and from each other): `omit … in`, a blank line, then
        # the theorem is still one command. Missing this leaves a dangling `omit … in` behind when
        # the theorem is inlined, which then swallows the next command (seen: an `end`).
        self.prefix = []
        i, first = self.l0 - 2, self.l0
        while i >= 0:
            if re.match(r"(omit|open|set_option|include)\b.* in$", lines[i].strip()) and indent_of(lines[i]) == 0:
                self.prefix.insert(0, lines[i].strip())
                first = i + 1
            elif lines[i].strip():
                break
            i -= 1
        self.l0x = first
        self.wrap_opens = []      # namespaces/opens to re-open around the inlined block


class Unroller:
    def __init__(self, path, graph_path, headlines, skip, clear_context=False, levels_path=""):
        self.path = path
        self.clear_context = clear_context
        # user -> lemmas it uses at two or more universe instantiations (level_uses.py)
        self.multi_level = {}
        if levels_path:
            for l in open(levels_path, encoding="utf-8"):
                if l.strip():
                    r = json.loads(l)
                    self.multi_level[r["name"]] = set(r["multiLevel"])
        self.src = open(path, encoding="utf-8").read()
        self.lines = self.src.split("\n")
        rows = [json.loads(l) for l in open(graph_path, encoding="utf-8") if l.strip()]
        rows = [r for r in rows if r["line0"] > 0]
        rows.sort(key=lambda r: r["line0"])
        self.decls = {r["name"]: Decl(r, self.lines) for r in rows}
        self.order = [r["name"] for r in rows]
        self.headlines = set(headlines)
        self.users = {n: set() for n in self.decls}
        for d in self.decls.values():
            for u in d.uses:
                if u in self.users:
                    self.users[u].add(d.name)
        # users in other files of a multi-file project (rows may carry "extUsers": count)
        for r in rows:
            for k in range(int(r.get("extUsers", 0))):
                self.users[r["name"]].add("<external %d>" % k)
        self.scopes = self.scan_scopes()
        self.reasons = {}
        self.parent = {}
        self.skip = set(skip)
        self.choose()

    # ---- scopes: namespace/section/open stack and variables in effect at each line -------------
    def scan_scopes(self):
        masked = mask(self.src).split("\n")
        stack = [{"tag": "<file>", "opens": [], "vars": [], "complex": False}]
        at = {}
        i = 0
        while i < len(masked):
            t = masked[i].strip()
            m = re.match(r"(noncomputable\s+)?(namespace|section)\b\s*(\S*)", t)
            if m and indent_of(masked[i]) == 0:
                stack.append({"tag": m.group(2) + " " + m.group(3), "opens": [], "vars": [], "complex": False})
            elif re.match(r"end\b", t) and indent_of(masked[i]) == 0 and len(stack) > 1:
                stack.pop()
            elif re.match(r"open\b", t) and indent_of(masked[i]) == 0 and not t.endswith(" in"):
                stack[-1]["opens"].append(t)
            elif re.match(r"variable\b", t) and indent_of(masked[i]) == 0:
                j = i
                text = self.lines[i]
                while j + 1 < len(masked) and masked[j + 1].startswith(" ") and masked[j + 1].strip():
                    j += 1
                    text += "\n" + self.lines[j]
                groups = self.binder_groups(text[text.index("variable") + len("variable"):])
                if groups is None:
                    stack[-1]["complex"] = True
                else:
                    stack[-1]["vars"] += groups
                i = j
            elif re.match(r"(universe|local|scoped|notation|attribute|omit|include|set_option)\b", t) \
                    and indent_of(masked[i]) == 0 and not t.endswith(" in"):
                stack[-1]["complex"] = stack[-1]["complex"] or t.split()[0] in ("omit", "include")
            ns, cur = [], ""
            for s_ in stack:
                if s_["tag"].startswith("namespace "):
                    for part in s_["tag"][len("namespace "):].split("."):
                        cur = (cur + "." + part) if cur else part
                        ns.append(cur)
            at[i + 1] = {"key": tuple((s["tag"], tuple(s["opens"])) for s in stack),
                         "ns": ns, "opens": [o for s_ in stack for o in s_["opens"]],
                         "vars": [g for s in stack for g in s["vars"]],
                         "complex": any(s["complex"] for s in stack)}
            i += 1
        return at

    @staticmethod
    def binder_groups(text):
        """Split `{a b : T} [C a] (x : U)` into groups; None if a group has no type (update form)."""
        m, groups, i = mask(text), [], 0
        while i < len(m):
            if m[i] in "([{⦃":
                depth, j = 1, i + 1
                while j < len(m) and depth:
                    depth += (m[j] in OPEN) - (m[j] in CLOSE)
                    j += 1
                g = text[i:j]
                inner = g[1:-1]
                if m[i] == "[":
                    names = []
                elif ":" not in mask(inner):
                    return None
                else:
                    names = inner[:mask(inner).index(":")].split()
                groups.append({"text": g, "names": names, "inst": m[i] == "["})
                i = j
            else:
                i += 1
        return groups

    # ---- candidate selection ---------------------------------------------------------------
    def choose(self):
        for name in self.order:
            d = self.decls[name]
            why = self.blocked(d)
            if why:
                self.reasons[name] = why
            else:
                self.parent[name] = next(iter(self.users[name]))
        self.rebuild_children()

    def blocked(self, d):
        if d.kind != "theorem":
            return "not a theorem"
        if d.name in self.headlines:
            return "headline"
        us = self.users[d.name]
        if len(us) != 1:
            return "used by %d declarations" % len(us)
        only = next(iter(us))
        if only not in self.decls:
            return "used in another file"
        u = self.decls[only]
        if u.kind != "theorem":
            return "user is a %s" % u.kind
        if d.name in u.type_uses:
            return "occurs in the user's statement"
        if d.name in self.multi_level.get(only, ()):
            # a local `have` has one universe instantiation; see lean/LevelUses.lean
            return "used at several universe instantiations"
        if d.name in self.skip:
            return "skipped by request"
        first = d.text.lstrip()
        if first.startswith("@["):
            return "has attributes"
        mm = mask(d.text)
        k = KEYWORD.search(mm)
        if not k or mm[:k.start()].strip():
            return "unrecognised header"
        if "." in k.group(2):
            return "dotted name"
        for pl in d.prefix:
            if pl.startswith("include"):
                return "has an `include … in` prefix"
            if pl.startswith("omit") and self.binder_groups(pl[len("omit"):-len(" in")]) is None:
                return "has an `omit … in` prefix that is not a list of binders"
            if pl.startswith("set_option") and "maxHeartbeats" not in pl:
                return "has a `set_option … in` prefix"
        if sig_end(mm, k.end()) < 0:
            return "no `:=` (pattern matching)"
        if re.search(r"\b(termination_by|decreasing_by)\b", mm):
            return "recursive"
        short = k.group(2)
        body = mm[sig_end(mm, k.end()):]
        if re.search(r"(?<![\w.'])" + re.escape(short) + r"(?![\w'])", body):
            return "refers to itself"
        mu = mask(u.text)
        ku = KEYWORD.search(mu)
        if not ku or sig_end(mu, ku.end()) < 0:
            return "user has no `:=` (pattern matching)"
        sd, su = self.scopes[d.l0], self.scopes[u.l0]
        if sd["complex"] or su["complex"]:
            return "scope uses omit/include or binder updates"
        need = [n for n in sd["ns"] if n not in su["ns"]]
        opens = [o for o in sd["opens"] if o not in su["opens"]]
        opens += [pl[:-len(" in")] for pl in d.prefix if pl.startswith("open")]
        if need or opens:
            # names in T may resolve through namespaces that are not open at U: re-open them
            # around the inlined block (only possible in a tactic proof)
            rest = mu[sig_end(mu, ku.end()) + 2:].lstrip()
            if not (rest.startswith("by") and not re.match(r"by[\w']", rest)):
                return "user is in a different namespace or open scope and has a term proof"
            if any(re.search(r"\b(hiding|renaming)\b|\(", o) for o in opens):
                return "scope has a selective open"
            d.wrap_opens = (["open " + " ".join(need)] if need else []) + opens
        else:
            d.wrap_opens = []
        return None

    def rebuild_children(self):
        for d in self.decls.values():
            d.children = []
        for name in self.order:
            if name in self.parent:
                self.decls[self.parent[name]].children.append(name)

    # ---- text generation -------------------------------------------------------------------
    def variable_binders(self, d, sig):
        """Section `variable` groups to copy in front of d's binders: those its signature `sig`
        (masked text) mentions, and the instance groups that only talk about copied variables."""
        used = set(re.findall(r"[^\W\d][\w']*", sig))
        extra = []
        included = set()
        omitted = set()
        for pl in d.prefix:
            if pl.startswith("omit"):
                omitted |= {re.sub(r"\s+", "", g["text"]) for g in self.binder_groups(pl[len("omit"):-len(" in")])}
        for g in self.scopes[d.l0]["vars"]:
            if not g["inst"] and any(n in used for n in g["names"]):
                extra.append(g["text"])
                included |= set(g["names"])
                used |= set(re.findall(r"[^\W\d][\w']*", mask(g["text"])))
        all_var_names = {n for g in self.scopes[d.l0]["vars"] for n in g["names"]}
        ordered = []
        for g in self.scopes[d.l0]["vars"]:
            if g["inst"]:
                ids = set(re.findall(r"[^\W\d][\w']*", mask(g["text"]))) & all_var_names
                if ids and ids <= included and re.sub(r"\s+", "", g["text"]) not in omitted:
                    ordered.append(g["text"])
            elif g["text"] in extra:
                ordered.append(g["text"])
        return ordered

    def clear_line(self, d, sig_text, sig_masked):
        """`clear * - names`: first tactic of an inlined lemma's proof, so that the proof runs in
        the context it was written for (its own binders) and not in the user's, which holds the
        user's hypotheses and every lemma inlined before it. Tactics that read the whole context
        (`aesop`, `simp_all`, `omega`, `linarith`, `positivity`, `assumption`) otherwise change
        behaviour or cost. Instances are kept by `clear * -` itself. None if the binders cannot
        be listed."""
        depth, colon = 0, len(sig_masked)
        for i, c in enumerate(sig_masked):
            if c in OPEN:
                depth += 1
            elif c in CLOSE:
                depth -= 1
            elif c == ":" and depth == 0:
                colon = i
                break
        groups = self.binder_groups(" ".join(self.variable_binders(d, sig_masked)) + " " + sig_text[:colon])
        if groups is None:
            return None
        names = []
        for g in groups:
            for n in g["names"]:
                if n != "_" and n not in names:
                    names.append(n)
        out, cur = [], "clear * -"
        for n in names:
            if len(cur) + 1 + len(n) > 96:
                out.append(cur)
                cur = "    " + n
            else:
                cur += " " + n
        return "\n".join(out + [cur])

    def as_have(self, d):
        """Text of d as a `have` block at indentation 0 (children already inlined)."""
        text = self.expanded(d)
        mm = mask(text)
        k = KEYWORD.search(mm)
        short = k.group(2)
        sig = mm[k.end():sig_end(mm, k.end())]
        ordered = self.variable_binders(d, sig)
        binders = (" " + " ".join(ordered)) if ordered else ""
        e = sig_end(mm, k.end())
        sig_text = re.sub(r"\b(Type|Sort)\*", r"\1 _", text[k.end():e])
        binders = re.sub(r"\b(Type|Sort)\*", r"\1 _", binders)
        block = "have " + short + binders + sig_text + text[e:]
        if d.wrap_opens:
            lines_ = shift(block, 2).split("\n")
            j = len(lines_) - 1
            while not lines_[j].split(self.MARK)[0].strip():
                j -= 1
            parts = lines_[j].split(self.MARK, 1)
            lines_[j] = parts[0].rstrip() + ")" + ((self.MARK + parts[1]) if len(parts) > 1 else "")
            head = "(" + " in\n".join(d.wrap_opens[:-1] + [d.wrap_opens[-1]]) + " in"
            block = head + "\n" + "\n".join(lines_)
        return block, short

    def expanded(self, d):
        """Text of d with its children inlined at the start of its proof (and, for an inlined d
        under --clear-context, the context cleared first)."""
        root = d.name not in self.parent
        hb = root and d.heartbeats is not None and d.heartbeats != self.own_budget(d, None)
        text = d.text
        mm = mask(text)
        k = KEYWORD.search(mm)
        e = sig_end(mm, k.end()) if k else -1
        clear = None
        if self.clear_context and not root and e >= 0:
            clear = self.clear_line(d, text[k.end():e], mm[k.end():e])
        if not d.children and clear is None:
            return d.text if not hb else "set_option maxHeartbeats %d in\n%s" % (d.heartbeats, d.text)
        head, rest = text[:e + 2], text[e + 2:]
        blocks = []
        for c in d.children:
            block, short = self.as_have(self.decls[c])
            blocks.append((c, block, short))
            full = self.decls[c].name
            # qualified references to the lemma inside the user become the local name
            rest = re.sub(r"(?<![\w.'])(?:[\w']+\.)+" + re.escape(short) + r"(?![\w'])",
                          lambda m: short if full.endswith(m.group(0)) else m.group(0), rest)
        rest_m = mask(rest)

        def front(ind):
            parts = ([shift(clear, ind)] if clear is not None else [])
            return "\n".join(parts + [shift(self.tag(c, block), ind) for c, block, _ in blocks])

        if rest_m.lstrip().startswith("by") and not re.match(r"by[\w']", rest_m.lstrip()):
            b = rest_m.index("by")
            after = rest[b + 2:]
            if rest_m[b + 2:].split("\n", 1)[0].strip():      # `by tac` on the same line
                first, _, tail = after.partition("\n")
                ind = 2
                body_lines = [" " * ind + first.strip()] + ([tail] if tail else [])
                after = "\n" + "\n".join(body_lines)
            else:
                ind = next((indent_of(l) for l in after.split("\n")[1:] if l.strip()), 2)
            new = head + rest[:b + 2] + "\n" + front(ind) + after
        else:
            first, nl, tail = rest.partition("\n")
            if first.strip():                                   # term starts on the `:=` line
                ind = 2
                body = " " * ind + first.strip() + (nl + tail if nl else "")
            else:
                ind = next((indent_of(l) for l in tail.split("\n") if l.strip()), 2)
                body = tail
            if clear is None:                                   # term-mode proof: term-mode `have`
                new = head + "\n" + front(ind) + "\n" + body
            else:                                               # the clear needs a tactic block
                one = body.strip("\n")
                if "\n" in one:      # keep the term's lines aligned with each other
                    new = head + " by\n" + front(ind) + "\n" + " " * ind + "exact\n" + shift(body, 2)
                else:
                    new = head + " by\n" + front(ind) + "\n" + " " * ind + "exact " + one.strip()
        if hb:
            new = "set_option maxHeartbeats %d in\n%s" % (d.heartbeats, new)
        return new

    MARK = "\u0001"

    def tag(self, name, block):
        """Mark every line of an inlined block with its lemma name (stripped before writing)."""
        return "\n".join(l + self.MARK + name for l in block.split("\n"))

    def render(self):
        out, owner, top, pos = [], [], [], 1
        roots = [n for n in self.order if n not in self.parent]
        removed = {n for n in self.parent}
        for name in self.order:
            d = self.decls[name]
            if d.l0 < pos:
                continue                     # nested inside a previous declaration's range
            gap = self.lines[pos - 1:(d.l0x if name in removed else d.l0) - 1]
            if name in removed and gap and not gap[-1].strip():
                gap = gap[:-1]               # drop one blank line with the removed declaration
            for l in gap:
                out.append(l); owner.append(None); top.append(None)
            if name not in removed:
                for l in self.expanded(d).split("\n"):
                    parts = l.split(self.MARK)
                    out.append(parts[0]); owner.append(parts[1] if len(parts) > 1 else None); top.append(name)
            pos = d.l1 + 1
        for l in self.lines[pos - 1:]:
            out.append(l); owner.append(None); top.append(None)
        return "\n".join(out), owner, top

    def root_of(self, name):
        while name in self.parent:
            name = self.parent[name]
        return name

    DEFAULT_HEARTBEATS = 200000

    @staticmethod
    def own_budget(d, default=DEFAULT_HEARTBEATS):
        """The limit a declaration states for itself (`set_option maxHeartbeats N in`), else `default`."""
        for q in d.prefix:
            m = re.match(r"set_option maxHeartbeats (\d+) in$", q)
            if m:
                return int(m.group(1))
        return default

    def subtree_budget(self, name):
        """Sum of the limits of a declaration and of everything inlined into it (0: unlimited)."""
        total, todo = 0, [name]
        while todo:
            d = self.decls[todo.pop()]
            b = self.own_budget(d)
            if b == 0:
                return 0
            total += b
            todo.extend(d.children)
        return total

    def carry_heartbeats(self):
        """The heartbeat limit counts a whole declaration, so a declaration that absorbs lemmas gets
        what its parts were allowed before: the sum of their limits (200000 where none is stated),
        times a factor that the build loop doubles on a timeout. Raising the limit one doubling per
        build instead (the earlier behaviour) spent half of all rounds of a long file on that."""
        for name in self.order:
            if name in self.parent:
                continue
            d = self.decls[name]
            if not d.children and d.hb_factor == 1:
                d.heartbeats = None
                continue
            total = self.subtree_budget(name)
            d.heartbeats = 0 if total == 0 else total * d.hb_factor

    def revert(self, name, why):
        self.reasons[name] = "reverted: " + why
        del self.parent[name]
        self.rebuild_children()


def build(cmd, path):
    p = subprocess.run(cmd, shell=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.decode("utf-8", "replace")
    base = os.path.basename(path)
    errs = []
    for m in re.finditer(r"^(?:error: )?\S*" + re.escape(base) + r":(\d+):\d+: (?:error: )?(.*)$", out, re.M):
        head = out[m.start():m.end()]
        if "error" not in head:
            continue
        nxt = re.search(r"^(?:error|warning|info|⚠|✖|✔|ℹ)", out[m.end():], re.M)
        tail = out[m.end():m.end() + (nxt.start() if nxt else 600)]
        errs.append((int(m.group(1)), (m.group(2) + " " + " ".join(tail.split()))[:400]))
    return p.returncode, errs, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("file"); ap.add_argument("graph")
    ap.add_argument("--headlines", required=True); ap.add_argument("--build", default="")
    ap.add_argument("--max-rounds", type=int, default=30); ap.add_argument("--report")
    ap.add_argument("--skip", default=""); ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--retry", action="store_true", help="re-try each reverted inline on its own at the end")
    ap.add_argument("--max-factor", type=int, default=8,
                    help="a declaration may get at most this many times the summed heartbeat limit of "
                         "its parts; beyond that inlines are undone instead")
    ap.add_argument("--clear-context", action="store_true",
                    help="start the proof of every inlined lemma with `clear * - <its binders>`, so that "
                         "it runs in the context it was written for")
    ap.add_argument("--levels", default="",
                    help="output of level_uses.py for the same build as the graph: lemmas that their "
                         "only user needs at several universe instantiations are not inlined")
    ap.add_argument("--seed", default="",
                    help="report of an earlier run on the same file and graph: start with its undone "
                         "inlines already undone (except those undone only for the heartbeat limit)")
    a = ap.parse_args()
    u = Unroller(a.file, a.graph, a.headlines.split(","), [s for s in a.skip.split(",") if s],
                 clear_context=a.clear_context, levels_path=a.levels)
    theorems = [d for d in u.decls.values() if d.kind == "theorem"]
    initial = len(u.parent)
    print("theorems %d, inline candidates %d" % (len(theorems), initial), flush=True)
    rounds, log = 0, []
    if a.seed:
        for e in json.load(open(a.seed)).get("log", []):
            n = e.get("decl")
            if e.get("action") == "revert" and "heartbeat" not in e.get("error", "") and n in u.parent:
                u.revert(n, "undone in an earlier run: " + e.get("error", "")[:60])
                log.append({"round": 0, "decl": n, "action": "revert", "in": e.get("in"),
                            "error": "seed: " + e.get("error", "")[:300]})
        print("seeded: %d inlines undone from %s" % (len(log), os.path.basename(a.seed)), flush=True)
    while True:
        u.carry_heartbeats()
        text, owner, top = u.render()
        if a.dry_run:
            open(a.file + ".unrolled", "w", encoding="utf-8").write(text)
            break
        open(a.file, "w", encoding="utf-8").write(text)
        rc, errs, out = build(a.build, a.file)
        rounds += 1
        print("round %d: inlined %d, exit %d, errors %d" % (rounds, len(u.parent), rc, len(errs)), flush=True)
        if rc == 0 and not errs:
            break
        if not errs or rounds >= a.max_rounds:
            print(out[-3000:])
            if a.report:
                json.dump({"file": a.file, "failed": True, "rounds": rounds, "errors": errs[:60], "log": log,
                           "inlined_into": dict(u.parent)}, open(a.report, "w"), indent=1, ensure_ascii=False)
            sys.exit("build failed without attributable errors" if not errs else "too many rounds")
        acted = set()
        seen = set()
        tainted = set()      # declarations that had an inline undone inside them in this round
        for line, msg in errs:
            t = top[line - 1] if line - 1 < len(top) else None
            o = owner[line - 1] if line - 1 < len(owner) else None
            if t is None or "unknown constant" in msg:
                continue
            mu = re.match(r"Unknown (?:identifier|constant) `([^`]+)`", msg)
            if mu:
                # a declaration that mentions an inlined lemma in its source without using it in
                # its proof term (so the graph did not list it as a user): undo that inline
                parts = mu.group(1).split(".")
                hit = [n for n in u.parent if any(n.split(".")[-1] == q for q in parts)]
                if hit:
                    for v in hit:
                        if (v, "rv") not in acted:
                            u.revert(v, "mentioned in the source of another declaration"); acted.add((v, "rv"))
                            log.append({"round": rounds, "decl": v, "action": "revert", "in": t, "error": msg[:200]})
                    continue
            timeout = "maximum number of heartbeats" in msg or "deterministic) timeout" in msg
            # One action per declaration for errors in its own text (later ones are often
            # consequences) and for timeouts (the limit counts the whole declaration); errors inside
            # different inlined lemmas are independent of each other and are all handled at once.
            key = (t, "hb") if timeout else (t, o)
            if key in seen:
                continue
            seen.add(key)
            if not timeout and (o if o is not None else t) in tainted:
                continue                     # probably a consequence of the error handled inside it
            if timeout:
                d = u.decls[t]
                if d.hb_factor >= a.max_factor:
                    # the enlarged declaration does not fit a multiple of what its parts were
                    # allowed: move its heaviest inlined lemma (with everything inlined into that
                    # one) back out. With nothing left to undo there is no action (counting one
                    # here made the loop spin without progress until the round limit).
                    kids = [c for c in d.children if c in u.parent]
                    if kids:
                        acted.add((t, "hb"))
                        big = max(kids, key=lambda c: (u.subtree_budget(c) or float("inf"),
                                                       u.decls[c].l1 - u.decls[c].l0))
                        u.revert(big, "user exceeds the heartbeat cap")
                        log.append({"round": rounds, "decl": big, "action": "revert", "in": t,
                                    "error": "heartbeat cap reached (%d times the summed limit)" % a.max_factor})
                    continue
                acted.add((t, "hb"))
                d.hb_factor *= 2
                log.append({"round": rounds, "decl": t, "action": "heartbeats", "factor": d.hb_factor,
                            "value": (u.subtree_budget(t) or 0) * d.hb_factor})
                continue
            if o is None:
                # error in the user's own text: undo the children mentioned on that line, else all
                d = u.decls[t]
                src_line = text.split("\n")[line - 1]
                hit = [c for c in d.children if re.search(r"(?<![\w.'])" + re.escape(c.split(".")[-1]) + r"(?![\w'])", src_line)]
                victims = hit or list(d.children)
            else:
                victims = [o]
            for v in victims:
                if v in u.parent and (v, "rv") not in acted:
                    tainted.update(chain(u, v))
                    u.revert(v, msg[:80]); acted.add((v, "rv"))
                    log.append({"round": rounds, "decl": v, "action": "revert", "in": t, "error": msg[:400],
                                "source_line": text.split("\n")[line - 1].strip()[:160]})
        if not acted:
            print(out[-3000:])
            for line, msg in errs[:20]:
                print("unattributed: line %d: %s" % (line, msg[:200]))
            if a.report:
                json.dump({"file": a.file, "failed": True, "rounds": rounds, "errors": errs[:60], "log": log,
                           "inlined_into": dict(u.parent)}, open(a.report, "w"), indent=1, ensure_ascii=False)
            sys.exit("errors could not be attributed to an inline")
    # Reverts are attributed by error position and can hit a neighbour of the real culprit:
    # try each reverted candidate once more, on its own, and keep it if the file still builds.
    retried = []
    if a.retry and not a.dry_run:
        for e in list(log):
            n = e["decl"]
            if e["action"] != "revert" or n in u.parent or n in retried:
                continue
            retried.append(n)
            users = u.users[n]
            if len(users) != 1 or next(iter(users)) not in u.decls:
                continue
            saved = dict(u.parent), u.reasons.get(n)
            u.parent[n] = next(iter(users))
            u.rebuild_children()
            u.carry_heartbeats()
            text, owner, top = u.render()
            open(a.file, "w", encoding="utf-8").write(text)
            rc, errs, out = build(a.build, a.file)
            ok = rc == 0 and not errs
            print("retry %s: %s" % (n.split(".")[-1], "kept" if ok else "still fails"), flush=True)
            if ok:
                u.reasons.pop(n, None)
                log.append({"round": "retry", "decl": n, "action": "reinstated"})
            else:
                u.parent = saved[0]
                u.rebuild_children()
        text, owner, top = u.render()
        open(a.file, "w", encoding="utf-8").write(text)
    kept = len(u.parent)
    why = {}
    for n, r in u.reasons.items():
        if u.decls[n].kind == "theorem":
            key = re.sub(r"\d+", "N", r.split(":")[0])
            why[key] = why.get(key, 0) + 1
    rep = {"file": a.file, "theorems_before": len(theorems), "candidates": initial, "inlined": kept,
           "theorems_after": len(theorems) - kept, "rounds": rounds, "not_inlined_reasons": why,
           "heartbeat_raises": {d.name: d.heartbeats for d in u.decls.values() if d.heartbeats},
           "max_nesting": max((len(chain(u, n)) for n in u.parent), default=0), "log": log,
           "inlined_into": {n: p for n, p in u.parent.items()}}
    if a.report:
        json.dump(rep, open(a.report, "w"), indent=1, ensure_ascii=False)
    print(json.dumps({k: v for k, v in rep.items() if k not in ("log", "inlined_into")}, ensure_ascii=False))


def chain(u, n):
    c = []
    while n in u.parent:
        n = u.parent[n]
        c.append(n)
    return c


if __name__ == "__main__":
    main()
