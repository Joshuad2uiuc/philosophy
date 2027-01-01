import Lean
import Philosophy
import Tests.Agency
import Tests.ApiStability
import Tests.BeautyBridge
import Tests.BeautyCritique
import Tests.Bilateral
import Tests.Boolean.All
import Tests.Bulgakov
import Tests.Cogito
import Tests.Context
import Tests.DivineExistence
import Tests.FirstSteps
import Tests.GauniloCritique
import Tests.HumeCritique
import Tests.Independent
import Tests.KantCritique
import Tests.Knowledge
import Tests.LeibnizBridge
import Tests.LiarBridge
import Tests.Ontological
import Tests.Persistence.All
import Tests.Premises
import Tests.ReadingExamples
import Tests.Reasons
import Tests.ReasonsBridge
import Tests.Relational
import Tests.RestrictedCritique
import Tests.Reuse.Bilateral
import Tests.Reuse.Choice
import Tests.Reuse.Inference
import Tests.Reuse.Modalities
import Tests.Reuse.Negation
import Tests.Reuse.Observation
import Tests.Reuse.Order
import Tests.Reuse.Paths
import Tests.Reuse.Profiles
import Tests.Reuse.Questions
import Tests.Reuse.Rankings
import Tests.Reuse.Scott
import Tests.Reuse.Standards
import Tests.Reuse.Totals
import Tests.Reuse.Uniqueness
import Tests.Reuse.Weights
import Tests.SleepingBeauty
import Tests.Studies
import Tests.Translations

/- Collect declarations by defining module, including those outside the root namespace.
   Reference lists are for navigation. They do not establish premise independence. -/
open Lean

/- Review prompts only. A proof can mention a hypothesis without needing it.
   Count proposition-valued binders in order, including unnamed arrows.
   Keep these observations separate from the public dependency graph. -/
private def inspectPremises (t : TheoremVal) : MetaM Json := do
  let env ← getEnv
  Meta.forallTelescope t.type fun xs goal => do
    let proof := (mkAppN t.value xs).headBeta
    let context ← getLCtx
    let mut count := 0
    let mut repeated := #[]
    let mut absent := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless ← Meta.isProp d.type do continue
      count := count + 1
      if Kernel.isDefEqGuarded env context d.type goal then
        repeated := repeated.push count
      unless proof.containsFVar x.fvarId! do
        absent := absent.push count
    return Json.mkObj [
      ("hypotheses", toJson count), ("repeated", toJson repeated), ("absent", toJson absent)]

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let home (n : Name) := match env.getModuleIdxFor? n with
    | some i => modules[i.toNat]!
    | none => Name.anonymous
  let here (n : Name) := (home n).getRoot == `Philosophy
  -- A public proof can refer to an earlier theorem only through an auxiliary
  -- lemma emitted by simp. Follow hidden bodies up to the next public names.
  -- A visited set bounds the walk even for recursive definitions.
  let references (e : Expr) : Array String := Id.run do
    let mut pending := e.getUsedConstants.toList
    let mut seen : NameSet := {}
    let mut refs := #[]
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if seen.contains n || !here n then continue
      seen := seen.insert n
      if n.isInternal || isPrivateName n then
        if let some body := (env.find? n).bind (fun ci => ci.value? (allowOpaque := true)) then
          pending := body.getUsedConstants.toList ++ pending
      else
        refs := refs.push n.toString
    return refs
  -- Test imports must never make an omitted library import appear complete.
  let mut library := ({} : NameSet).insert `Philosophy
  for mod in modules.reverse, data in env.header.moduleData.reverse do
    if library.contains mod then
      for dep in data.imports do
        if dep.module.getRoot == `Tests then throwError "Library imported {dep.module}"
        if dep.module.getRoot == `Philosophy then library := library.insert dep.module
  let mut listed : NameSet := {}
  let mut rows := #[]
  let mut edges := #[]
  let mut extraTheorems := #[]
  let mut claims : Array TheoremVal := #[]
  for mod in modules, data in env.header.moduleData do
    if mod.getRoot != `Philosophy && mod.getRoot != `Tests then continue
    unless data.isModule do throwError "Begin {mod} with 'module'"
    let deps := data.imports.filter fun dep =>
      dep.module.getRoot == `Philosophy || dep.module.getRoot == `Tests
    edges := edges.push (mod.toString, Json.mkObj <| deps.toList.map fun dep =>
      (dep.module.toString, toJson dep.isExported))
    let mut extra := #[]
    for n in data.constNames do
      let some info := env.find? n | throwError "Cannot inspect {n} in {mod}"
      if info matches .axiomInfo _ then throwError "Local axiom {n}"
      let axioms ← collectAxioms n
      for a in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "{n} depends on unapproved axiom {a}"
      -- Two independent clients can both trigger generation of the same equation
      -- lemma. Audit the imports above, then report the resolved name just once.
      if listed.contains n then continue
      listed := listed.insert n
      -- Keep the full replay separate from the names that readers can cite.
      if !library.contains mod || n.isInternal || isPrivateName n then
        if info.isTheorem then extra := extra.push n.toString
        continue
      let (kind, body) := match info with
        | .thmInfo t => ("theorem", references t.value)
        | .defnInfo d => ("definition", references d.value)
        | _ => ("other", #[])
      let generated ← Elab.Command.liftCoreM <| isAutoDeclOrPrivate_Internal n
      -- Lean 4.37 generates ofNat_ctorIdx for DecidableEq on enumerations.
      -- Keep these proofs in replay while excluding them as catalog targets.
      let enumLemma := match n with
        | .str typeName "ofNat_ctorIdx" => (env.find? typeName matches some (.inductInfo _))
        | _ => false
      let generated := generated || enumLemma || env.isProjectionFn n
      if let .thmInfo t := info then
        unless generated do
          claims := claims.push t
      rows := rows.push <| Json.mkObj [
        ("name", toJson n.toString), ("module", toJson mod.toString),
        ("kind", toJson kind), ("generated", toJson generated),
        ("axioms", toJson (axioms.map Name.toString)),
        ("typeUses", toJson (references info.type)), ("bodyUses", toJson body)]
    unless extra.isEmpty do
      extraTheorems := extraTheorems.push (mod.toString, toJson extra)
  let imports := (modules.filter library.contains).map Name.toString
  let tests := (modules.filter fun n => n.getRoot == `Tests).map Name.toString
  let premises ← Elab.Command.liftTermElabM do
    claims.mapM fun t => do
      return (t.name.toString, ← inspectPremises t)
  let inventory := Json.mkObj [
    ("premises", Json.mkObj premises.toList),
    ("imports", Json.mkObj edges.toList), ("extraTheorems", Json.mkObj extraTheorems.toList),
    ("modules", toJson imports), ("tests", toJson tests), ("declarations", Json.arr rows)]
  IO.FS.writeFile ".lake/inventory.json" inventory.pretty
