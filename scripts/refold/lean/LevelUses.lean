/-
Universe instantiations of the uses inside one module (our own tool, read from the built
environment).

`LevelUses.dump modName` prints one JSON line per user-level declaration of module `modName` that
uses another declaration of the module at two or more universe instantiations:
  {"name": user, "multiLevel": [used declarations]}
A lemma that its only user needs at two instantiations cannot become a local `have` in that user:
a local hypothesis has one fixed universe instantiation. Lean does not report this as an error at
the `have`; the two uses silently force the levels to be equal, and the clash surfaces far away
as a unification that fails very slowly (seen: a declaration that had compiled as fifteen pieces
within 200000 heartbeats each did not finish in 24 million).

Uses are counted per constant in which they occur: the same level list in the declaration itself
and in one of its auxiliary constants counts as two, because their level parameters cannot be
compared. This errs towards reporting.
-/
import Lean

open Lean

namespace LevelUses

def dump (modName : Name) : CoreM Unit := do
  let env ← getEnv
  let some midx := env.getModuleIdx? modName | throwError "LevelUses: module {modName} not imported"
  let names := env.header.moduleData[midx.toNat]!.constNames
  let inModule : NameSet := names.foldl (fun s n => s.insert n) {}
  let mut anchors : NameSet := {}
  for n in names do
    let some ci := env.find? n | continue
    if ci matches .ctorInfo _ then continue
    if ci matches .recInfo _ then continue
    if (env.getProjectionFnInfo? n).isSome then continue
    if n.isInternalDetail then continue
    if isAuxRecursor env n || isNoConfusion env n then continue
    if (← findDeclarationRanges? n).isSome then anchors := anchors.insert n
  let anchorOf (n : Name) : Name := Id.run do
    if anchors.contains n then return n
    let mut p := n
    while !p.isAnonymous do
      p := p.getPrefix
      if anchors.contains p then return p
    return n
  -- user declaration ↦ used declaration ↦ distinct (constant it occurs in, level list)
  let mut seen : NameMap (NameMap (Array (Name × List Level))) := {}
  for n in names do
    let some ci := env.find? n | continue
    let some v := (match ci with
      | .defnInfo d => some d.value
      | .thmInfo t => some t.value
      | .opaqueInfo o => some o.value
      | _ => none) | continue
    let a := anchorOf n
    let ref ← IO.mkRef (({} : NameMap (Array (Name × List Level))))
    v.forEach' fun e => do
      if let .const c ls := e then
        if inModule.contains c && anchors.contains c && c != a then
          ref.modify fun m =>
            let cur := (m.find? c).getD #[]
            if cur.contains (n, ls) then m else m.insert c (cur.push (n, ls))
      return true
    let found ← ref.get
    let mut m := (seen.find? a).getD {}
    for (c, xs) in found.toList do
      let mut cur := (m.find? c).getD #[]
      for x in xs do
        unless cur.contains x do cur := cur.push x
      m := m.insert c cur
    seen := seen.insert a m
  for (a, m) in seen.toList do
    let multi := m.toList.filter (fun (_, xs) => xs.size ≥ 2) |>.map (fun (c, _) => (Json.str (toString c)).compress)
    unless multi.isEmpty do
      IO.println <| "{\"name\":" ++ (Json.str (toString a)).compress ++ ",\"multiLevel\":["
        ++ ",".intercalate multi ++ "]}"

end LevelUses
