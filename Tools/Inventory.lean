import Lean
import Philosophy
import Tests.Context
import Tests.Independent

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
  -- Test imports must never make an omitted library import appear complete.
  let mut library := ({} : NameSet).insert `Philosophy
  for mod in modules.reverse, data in env.header.moduleData.reverse do
    if library.contains mod then
      for dep in data.imports do
        if dep.module.getRoot == `Tests then throwError "Library imported {dep.module}"
        if dep.module.getRoot == `Philosophy then library := library.insert dep.module
  let mut rows := #[]
  for mod in modules, data in env.header.moduleData do
    if mod.getRoot != `Philosophy && mod.getRoot != `Tests then continue
    for n in data.constNames do
      let some info := env.find? n | continue
      if info matches .axiomInfo _ then throwError "Local axiom {n}"
      let axioms ← collectAxioms n
      for a in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "{n} depends on unapproved axiom {a}"
      if !library.contains mod || n.isInternal || isPrivateName n then continue
      let (kind, body) := match info with
        | .thmInfo t => ("theorem", references t.value)
        | .defnInfo d => ("definition", references d.value)
        | _ => ("other", #[])
      let generated ← Elab.Command.liftCoreM <| isAutoDeclOrPrivate_Internal n
      rows := rows.push <| Json.mkObj [
        ("name", toJson n.toString), ("module", toJson mod.toString),
        ("kind", toJson kind), ("generated", toJson (generated || env.isProjectionFn n)),
        ("axioms", toJson (axioms.map Name.toString)),
        ("typeUses", toJson (references info.type)), ("bodyUses", toJson body)]
  let imports := (modules.filter library.contains).map Name.toString
  let tests := (modules.filter fun n => n.getRoot == `Tests).map Name.toString
  let inventory := Json.mkObj [
    ("modules", toJson imports), ("tests", toJson tests), ("declarations", Json.arr rows)]
  IO.FS.writeFile ".lake/inventory.json" inventory.pretty
