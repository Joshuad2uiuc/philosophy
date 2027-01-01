import Lean
import Philosophy

/-!
Find candidates for reuse in compiled code. A shared body can mean two authors chose the
same mathematical operation, or simply used the same Boolean for an example. Review both
uses. Theorem matches concern their statements only. See Docs/Foundations.md.
-/

open Lean

namespace FindReuse

-- Ignore source annotations and expand project abbreviations. Two more layers expose
-- short wrappers such as Fission.plan and TwinEarth.Fixes without
-- normalizing arbitrary computations. The kernel checks the original declarations.
private partial def shape (env : Environment) (e : Expr) (expand : Nat := 2) : Expr :=
  e.replace fun sub => Id.run do
    if sub.isMData then return some (shape env sub.consumeMData expand)
    if let .const n us := sub.getAppFn then
      if n.getRoot == `Philosophy then
        if let some (.defnInfo d) := env.find? n then
          if expand > 0 || (d.hints matches .abbrev) then
            let value := d.value.instantiateLevelParams d.levelParams us
            let remaining := if d.hints matches .abbrev then expand else expand - 1
            return some (shape env (mkAppN value sub.getAppArgs).headBeta remaining)
    return none

private structure Entry where
  name : Name
  levels : List Level
  type : Expr
  typeKey : Expr
  bodyKey : Option Expr

private def entries (env : Environment) : Elab.Command.CommandElabM (Array Entry) := do
  let mut result := #[]
  let mut listed : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot != `Philosophy then continue
    for n in data.constNames do
      -- Multiple modules can generate the same equation lemma.
      if n.isInternal || isPrivateName n || env.isProjectionFn n || listed.contains n then continue
      listed := listed.insert n
      let some ci := env.find? n | continue
      unless (ci matches .defnInfo _) || ci.isTheorem do continue
      if (← Elab.Command.liftCoreM <| isAutoDeclOrPrivate_Internal n) then continue
      let levels := ci.levelParams.zipIdx.map fun (_, i) => Level.param (.mkSimple s!"u{i}")
      let inst (e : Expr) := e.instantiateLevelParams ci.levelParams levels
      let body := match ci with
        | .defnInfo d => some (shape env (inst d.value))
        | _ => none
      result := result.push ⟨n, levels, inst ci.type, shape env (inst ci.type), body⟩
  return result.qsort fun a b => Name.lt a.name b.name

-- A later round can recognize two statements written using equivalent local definitions.
-- Representatives affect the next search only. Never rewrite the library or its inventory.
private def search (env : Environment) (items : Array Entry) : CoreM Json := do
  let mut reps : NameMap Name := {}
  for _ in [:items.size + 1] do
    let replace (e : Expr) := e.replace fun
      | .const n ls => (reps.find? n).map fun rep => mkConst rep ls
      | _ => none
    let mut seen : Std.HashMap (Nat × Expr × Option Expr) Entry := {}
    let mut next : NameMap Name := {}
    let mut groups : NameMap (Array Name) := {}
    for item in items do
      let key := (item.levels.length, replace item.typeKey, item.bodyKey.map replace)
      if let some first := seen[key]? then
        unless Kernel.isDefEqGuarded env {} item.type first.type do
          throwError "Unconfirmed type match for {first.name} and {item.name}"
        if item.bodyKey.isSome then
          unless Kernel.isDefEqGuarded env {} (mkConst item.name item.levels)
              (mkConst first.name first.levels) do
            throwError "Unconfirmed definition match for {first.name} and {item.name}"
          next := next.insert item.name first.name
        let group := (groups.find? first.name).getD #[first.name]
        groups := groups.insert first.name (group.push item.name)
      else
        seen := seen.insert key item
    -- After a stable round, definitions inside the theorem types have stable keys too.
    if reps.toList == next.toList then
      return toJson (groups.toList.map fun (_, group) => group.map Name.toString)
    reps := next
  throwError "Reuse search did not stabilize"

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let items ← entries env
  let groups ← Elab.Command.liftCoreM <| search env items
  IO.FS.writeFile ".lake/reuse.json" groups.pretty

end FindReuse
