import Lean
import Philosophy

/- Collect declarations by defining module, including those outside the root namespace.
   Reference lists are for navigation. They do not establish premise independence. -/
open Lean

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let home (n : Name) := match env.getModuleIdxFor? n with
    | some i => modules[i.toNat]!
    | none => Name.anonymous
  let here (n : Name) := (home n).getRoot == `Philosophy
  let references (e : Expr) :=
    (e.getUsedConstants.filter fun n => here n && !n.isInternal).map Name.toString
  let mut rows := #[]
  for mod in modules, data in env.header.moduleData do
    if mod.getRoot != `Philosophy then continue
    for n in data.constNames do
      let some info := env.find? n | continue
      if info matches .axiomInfo _ then throwError "Local axiom {n}"
      if n.isInternal || isPrivateName n then continue
      let (kind, body) := match info with
        | .thmInfo t => ("theorem", references t.value)
        | .defnInfo d => ("definition", references d.value)
        | _ => ("other", #[])
      let axioms ← collectAxioms n
      for a in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "{n} depends on unapproved axiom {a}"
      rows := rows.push <| Json.mkObj [
        ("name", toJson n.toString), ("module", toJson mod.toString),
        ("kind", toJson kind), ("axioms", toJson (axioms.map Name.toString)),
        ("typeUses", toJson (references info.type)), ("bodyUses", toJson body)]
  let imports := (modules.filter fun n => n.getRoot == `Philosophy).map Name.toString
  let inventory := Json.mkObj [("modules", toJson imports), ("declarations", Json.arr rows)]
  IO.FS.writeFile ".lake/inventory.json" inventory.pretty
