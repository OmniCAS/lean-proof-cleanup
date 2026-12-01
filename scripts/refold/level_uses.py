"""Which declarations of a built module use another one at two or more universe instantiations.

Usage: python3 -I level_uses.py MODULE OUT.jsonl
Environment: REFOLD_REPO (working copy, default: current directory), REFOLD_ISOLATE (network-denying
command prefix, as for gate.py). MODULE must be built. Runs lean/LevelUses.lean on it and writes
one JSON line per user: {"name": user, "multiLevel": [used declarations]}. `unroll.py --levels`
reads the file and leaves those lemmas where they are.
"""
import os
import subprocess
import sys

REPO = os.path.abspath(os.environ.get("REFOLD_REPO", os.getcwd()))
HERE = os.path.dirname(os.path.abspath(__file__))


def isolate():
    v = os.environ.get("REFOLD_ISOLATE")
    if v is not None:
        return v.split()
    if sys.platform == "darwin":
        return ["sandbox-exec", "-p", "(version 1)(allow default)(deny network*)"]
    return ["unshare", "-r", "-n"]


def main():
    module, out = sys.argv[1], sys.argv[2]
    tool = open(os.path.join(HERE, "lean", "LevelUses.lean"), encoding="utf-8").read()
    tmp = os.path.join(REPO, ".lake", "gate-tmp")
    os.makedirs(tmp, exist_ok=True)
    f = os.path.join(tmp, "LevelUses_" + module.replace(".", "_") + ".lean")
    # imports first; the tool's own header comment and `import Lean` follow
    open(f, "w", encoding="utf-8").write("import %s\n%s\n#eval LevelUses.dump `%s\n" % (module, tool, module))
    p = subprocess.run(isolate() + ["lake", "env", "lean", f], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode != 0:
        sys.exit("LevelUses failed: " + p.stdout.decode()[-2000:] + p.stderr.decode()[-2000:])
    rows = [l for l in p.stdout.decode().splitlines() if l.startswith("{")]
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w", encoding="utf-8") as fh:
        fh.write("\n".join(rows) + ("\n" if rows else ""))
    print("%s: %d declarations use another one at several universe instantiations" % (module, len(rows)))


if __name__ == "__main__":
    main()
