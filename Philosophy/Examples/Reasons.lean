module

public import Philosophy.Logic.Reasons.Controls

/-!
# Three finite illustrations of NMMS

The rules are those of Ulf Hlobil, chapter 3 of Hlobil and Brandom,
*Reasons for Logic, Logic for Reasons* (2025), pp. 109–115, as formalized in
`Philosophy.Logic.Reasons.NMMS`. The scenarios and atomic judgments here are
constructed illustrations. Each base grants Containment (`Overlap` in
`Controls`) and the specified additional rows. No rule of weakening is assumed.

In the tables, `left` marks a premise and `right` a conclusion. A row with
only premises records an incompatibility. A missing row records no license
for that sequent. To rule out a derivation we use the invertible rules and
atomic conservativity, including when a sequent has an empty conclusion side.
-/

@[expose] public section
namespace Philosophy.Examples.Reasons

open Philosophy.Logic.Reasons Signed Formula

variable {α : Type} [DecidableEq α]

/-- An explicit conditional keeps every other item of evidence in place. -/
theorem conditional_iff (I : Base α) (s : Sequent α) (a b : α) :
    Derives I (insert (right (imp (atom a) (atom b))) (liftBase s)) ↔
      I (insert (left a) (insert (right b) s)) := by
  rw [imp_right_iff, ← conservative I (insert (left a) (insert (right b) s))]
  simp [liftBase, literal]

/-- For an atomic conclusion a positive reason and a reason against it
ask for different entries in the same table. -/
theorem verdicts (I : Base α) (s : Sequent α) (a : α) :
    (Derives I (insert (right (atom a)) (liftBase s)) ↔ I (insert (right a) s)) ∧
    (Derives I (insert (right (neg (atom a))) (liftBase s)) ↔ I (insert (left a) s)) := by
  rw [neg_right_iff, ← conservative I (insert (right a) s), ← conservative I (insert (left a) s)]
  simp [liftBase, literal]

namespace Match

/- The evidence concerns one match at one strike. Soaking occurred before
the strike. A drying report, if present, covers the interval after any
soaking and before the strike. These atoms describe a history. -/
inductive StrikeFact where
  | struck | soaked | dried | lights
  deriving DecidableEq

open StrikeFact

/-- The three extra rows specify how this example treats a strike. -/
def base : Base StrikeFact := fun s =>
  Overlap s ∨ s = {left struck, right lights} ∨
    s = {left struck, right lights, left dried} ∨
    s = {left struck, right lights, left soaked, left dried}

def history (wet dry : Bool) : Sequent StrikeFact :=
  (if wet then {left soaked} else ∅) ∪ (if dry then {left dried} else ∅)

def forecast : Formula StrikeFact := imp (atom struck) (atom lights)

theorem strike_table (wet dry : Bool) :
    base (insert (left struck) (insert (right lights) (history wet dry))) ↔
      wet = false ∨ dry = true := by
  cases wet <;> cases dry <;> simp [history, base, Overlap, swapSide]
  decide

/-- The same conditional survives exactly the histories licensed by the table. -/
theorem forecast_iff (wet dry : Bool) :
    Derives base (insert (right forecast) (liftBase (history wet dry))) ↔
      wet = false ∨ dry = true :=
  (conditional_iff base (history wet dry) struck lights).trans (strike_table wet dry)

theorem defeat_and_recovery :
    Derives base {right forecast} ∧
    ¬ Derives base {right forecast, left (atom soaked)} ∧
    Derives base {right forecast, left (atom soaked), left (atom dried)} := by
  have fromTable := And.intro (forecast_iff false false)
    (And.intro (forecast_iff true false) (forecast_iff true true))
  simpa [history, liftBase, literal] using fromTable

/-- The reports can also be stated inside the antecedent. The new
conditional then needs no side premise. -/
theorem explicit_histories :
    ¬ Derives base {right (imp (conj (atom struck) (atom soaked)) (atom lights))} ∧
    Derives base {right (imp (conj (conj (atom struck) (atom soaked)) (atom dried))
      (atom lights))} := by
  have wet : ¬ base {left struck, left soaked, right lights} := by
    rw [Finset.pair_comm (left soaked) (right lights)]
    simpa [history] using strike_table true false
  have dry : base {left struck, left soaked, left dried, right lights} := by
    have e := (strike_table true true).mpr (.inr rfl)
    have order : insert (left struck) (insert (right lights) (history true true)) =
        {left struck, left soaked, left dried, right lights} := by decide
    exact order ▸ e
  have no := mt (conservative base _).mp wet
  have yes := Derives.base (I := base) dry
  constructor
  · intro proof
    have h := (imp_right_iff (I := base) (s := ∅)
      (a := conj (atom struck) (atom soaked)) (b := atom lights)).mp proof
    apply no
    simpa [liftBase, literal] using conj_left_iff.mp h
  · exact .impR (s := ∅) (.conjL (.conjL (by simpa [liftBase, literal] using yes)))

/-- The drying report licenses no prediction of fire without a strike. -/
theorem drying_alone :
    ¬ Derives base {right (atom lights), left (atom soaked), left (atom dried)} := by
  have missing : ¬ base {right lights, left soaked, left dried} := by
    simp [base, Overlap, swapSide]
    decide
  simpa [liftBase, literal] using mt (conservative base _).mp missing

end Match

namespace Library

/- The catalogue lists a copy. A checkout is recorded. A subsequent
reshelving scan may supersede that checkout. We retain the history of
both scans, including the earlier checkout, in the final context. -/
inductive Record where
  | listed | checkout | reshelved | onShelf
  deriving DecidableEq

inductive Stage where
  | catalogue | loan | back
  deriving DecidableEq

open Record Stage

/-- The checkout makes shelf presence incompatible with this record.
The later scan provides positive grounds for shelf presence. -/
def base : Base Record := fun s =>
  Overlap s ∨ s = {left onShelf, left checkout, left listed} ∨
    s = {right onShelf, left reshelved, left checkout, left listed}

def evidence : Stage → Sequent Record
  | catalogue => {left listed}
  | loan => {left checkout, left listed}
  | back => {left reshelved, left checkout, left listed}

theorem circulation_table (t : Stage) :
    (base (insert (right onShelf) (evidence t)) ↔ t = back) ∧
    (base (insert (left onShelf) (evidence t)) ↔ t = loan) := by
  cases t <;> simp [base, evidence, Overlap, swapSide]
  all_goals decide

/-- A missing positive row by itself says nothing about negative support.
Right negation is licensed by the incompatibility row. -/
theorem shelf_iff (t : Stage) :
    (Derives base (insert (right (atom onShelf)) (liftBase (evidence t))) ↔ t = back) ∧
    (Derives base (insert (right (neg (atom onShelf))) (liftBase (evidence t))) ↔ t = loan) := by
  obtain ⟨p,n⟩ := verdicts base (evidence t) onShelf
  exact ⟨p.trans (circulation_table t).1, n.trans (circulation_table t).2⟩

theorem silence :
    ¬ Derives base {right (atom onShelf), left (atom listed)} ∧
    ¬ Derives base {right (neg (atom onShelf)), left (atom listed)} := by
  simpa [evidence, liftBase, literal] using shelf_iff catalogue

/-- The checkout gives a reason against shelf presence even though
catalogue membership alone leaves the issue open. -/
theorem loan_opposes :
    Derives base {right (neg (atom onShelf)), left (atom checkout), left (atom listed)} := by
  have clash := (circulation_table loan).2.mpr rfl
  apply Derives.negR (s := {left (atom checkout), left (atom listed)})
  simpa [evidence, liftBase, literal] using Derives.base (I := base) clash

theorem reversal :
    Derives base {right (atom onShelf), left (atom reshelved),
      left (atom checkout), left (atom listed)} ∧
    ¬ Derives base {right (neg (atom onShelf)), left (atom reshelved),
      left (atom checkout), left (atom listed)} := by
  simpa [evidence, liftBase, literal] using shelf_iff back

end Library

namespace Curtain

/- On a powered stage curtain, a press in either direction starts motion.
On a simultaneous press an interlock stops the motor. A replacement
controller gives the raise command priority. In a third panel the joint
response is undocumented. Power remains an explicit side premise. -/
inductive Signal where
  | power | raiseButton | lowerButton | moving
  deriving DecidableEq

inductive Controller where
  | interlock | undocumented | priority
  deriving DecidableEq

open Signal Controller

def bothButtons : Sequent Signal := {left raiseButton, left lowerButton, left power}

/-- Only the two possible judgments about a simultaneous press vary. -/
def base (panel : Controller) : Base Signal := fun s =>
  Overlap s ∨ s = {left raiseButton, left power, right moving} ∨
    s = {left lowerButton, left power, right moving} ∨
    (panel = priority ∧ s = insert (right moving) bothButtons) ∨
    (panel = interlock ∧ s = insert (left moving) bothButtons)

theorem motor_table (panel : Controller) :
    base panel {left raiseButton, left power, right moving} ∧
    base panel {left lowerButton, left power, right moving} ∧
    (base panel (insert (right moving) bothButtons) ↔ panel = priority) ∧
    (base panel (insert (left moving) bothButtons) ↔ panel = interlock) := by
  cases panel <;> simp [base, Overlap, swapSide, bothButtons]
  all_goals decide

def eitherButton : Formula Signal := disj (atom raiseButton) (atom lowerButton)

def runs (I : Base Signal) : Prop :=
  Derives I {left eitherButton, left (atom power), right (atom moving)}

/-- Inverting left disjunction reveals the simultaneous press as a third
requirement on any proposed motor table. -/
theorem three_cases (I : Base Signal) :
    runs I ↔
      I {left raiseButton, left power, right moving} ∧
      I {left lowerButton, left power, right moving} ∧
      I (insert (right moving) bothButtons) := by
  unfold runs eitherButton
  rw [disj_left_iff]
  have order : insert (right moving) bothButtons =
      {left raiseButton, left lowerButton, left power, right moving} := by decide
  simpa [order, liftBase, literal] using
    and_congr (conservative I {left raiseButton, left power, right moving})
      (and_congr (conservative I {left lowerButton, left power, right moving})
        (conservative I (insert (right moving) bothButtons)))

theorem separate_presses (panel : Controller) :
    Derives (base panel) {left (atom raiseButton), left (atom power), right (atom moving)} ∧
    Derives (base panel) {left (atom lowerButton), left (atom power), right (atom moving)} := by
  obtain ⟨up, down, _⟩ := motor_table panel
  simpa [liftBase, literal] using And.intro (Derives.base (I := base panel) up)
    (Derives.base (I := base panel) down)

theorem panel_iff (panel : Controller) :
    (runs (base panel) ↔ panel = priority) ∧
    (Derives (base panel) (insert (right (neg (atom moving))) (liftBase bothButtons)) ↔
      panel = interlock) := by
  obtain ⟨up, down, yes, no⟩ := motor_table panel
  refine ⟨?_, (verdicts (base panel) bothButtons moving).2.trans no⟩
  rw [three_cases]
  exact ⟨fun h => yes.mp h.2.2, fun e => ⟨up, down, yes.mpr e⟩⟩

theorem repair :
    ¬ runs (base interlock) ∧ ¬ runs (base undocumented) ∧ runs (base priority) := by
  simp [panel_iff]

/-- Even the replacement controller still requires the power premise. -/
theorem power_required :
    ¬ Derives (base priority) {left eitherButton, right (atom moving)} := by
  have absent : ¬ base priority {left raiseButton, right moving} := by
    simp [base, Overlap, swapSide, bothButtons]
    decide
  intro proof
  have up := (disj_left_iff.mp proof).1
  apply absent
  apply (conservative ..).mp
  simpa [liftBase, literal] using up

end Curtain

end Philosophy.Examples.Reasons
end
