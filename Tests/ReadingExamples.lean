module

import Std

/-!
# Synthetic tests of rival rules

The first tests count disagreements with stipulated classifications. Their rows can
repeat. The rescue test separately checks every possible choice menu. The token
attribution test quantifies over candidate subjects and time-indexed existence.
The source exercises took their themes from Gödel and Scott on essence,
Descartes on thought, Mackie, Walton and Rowe on rescue, Hume and Norton
on induction, and Hume, Russell and Mavrodes on duty. The stipulated answers
are synthetic examples. They carry no attribution to those authors.
-/

namespace Philosophy.Tests.ReadingExamples

namespace FiniteReadings
-- Each row ends with a proposed answer. Count discrepancies only on these rows.
abbrev Row := Bool × Bool × Bool × Bool
def extra (f : Row → Bool) (rows : List Row) := (rows.filter fun r => f r && !r.2.2.2).length
def missing (f : Row → Bool) (rows : List Row) := (rows.filter fun r => !f r && r.2.2.2).length

namespace Essence
-- Counts as an essence
-- t = Entails my properties
-- p = I possess it
-- s = Instantiated somewhere
def rows : List Row := [
  (true, false, false, false), -- Empty here · no remote instance
  (true, false, true, false), -- Empty here · remote instance
  (true, true, true, true), -- x · no remote instance
  (true, true, true, true), -- x · remote instance
  (false, false, true, false), -- y · no remote instance
  (false, false, true, false), -- y · remote instance
  (false, true, true, false), -- x and y · no remote instance
  (false, true, true, false)] -- x and y · remote instance
def entails : Row → Bool := fun ⟨t, _, _, _⟩ => t
theorem entails_audit :
    extra entails rows = 2 ∧
    missing entails rows = 0 := by decide
def entailsAndPossessed : Row → Bool := fun ⟨t, p, _, _⟩ => (t && p)
theorem entails_and_possessed_audit :
    extra entailsAndPossessed rows = 0 ∧
    missing entailsAndPossessed rows = 0 := by decide
end Essence

namespace Attribution
-- Warrants Ada’s existence now
-- l = A live thought
-- m = Ada is the thinker
-- b = An embodied thinker
def rows : List Row := [
  (true, true, false, true), -- Live · Ada without a body
  (true, true, true, true), -- Live · Ada embodied
  (true, false, false, false), -- Live · Bo without a body
  (true, false, true, false), -- Live · Bo embodied
  (false, true, false, false), -- Recording · Ada without a body
  (false, true, true, false), -- Recording · Ada embodied
  (false, false, false, false), -- Recording · Bo without a body
  (false, false, true, false)] -- Recording · Bo embodied
def live : Row → Bool := fun ⟨l, _, _, _⟩ => l
theorem live_audit :
    extra live rows = 2 ∧
    missing live rows = 0 := by decide
def liveAndMine : Row → Bool := fun ⟨l, m, _, _⟩ => (l && m)
theorem live_and_mine_audit :
    extra liveAndMine rows = 0 ∧
    missing liveAndMine rows = 0 := by decide
end Attribution

namespace RescuePolicy
-- Admissible rescue
-- c = All feasible saves made
-- k = Rescues conflict
-- s = Someone saved
def rows : List Row := [
  (true, false, false, true), -- neither → neither
  (true, false, true, true), -- A → A
  (false, false, false, false), -- neither / A → neither
  (true, false, true, true), -- neither / A → A
  (true, false, true, true), -- B → B
  (false, false, false, false), -- neither / B → neither
  (true, false, true, true), -- neither / B → B
  (false, true, true, true), -- A / B → A
  (false, true, true, true), -- A / B → B
  (false, true, false, false), -- neither / A / B → neither
  (false, true, true, true), -- neither / A / B → A
  (false, true, true, true), -- neither / A / B → B
  (true, false, true, true), -- both → both
  (false, false, false, false), -- neither / both → neither
  (true, false, true, true), -- neither / both → both
  (false, false, true, false), -- A / both → A
  (true, false, true, true), -- A / both → both
  (false, false, false, false), -- neither / A / both → neither
  (false, false, true, false), -- neither / A / both → A
  (true, false, true, true), -- neither / A / both → both
  (false, false, true, false), -- B / both → B
  (true, false, true, true), -- B / both → both
  (false, false, false, false), -- neither / B / both → neither
  (false, false, true, false), -- neither / B / both → B
  (true, false, true, true), -- neither / B / both → both
  (false, false, true, false), -- A / B / both → A
  (false, false, true, false), -- A / B / both → B
  (true, false, true, true), -- A / B / both → both
  (false, false, false, false), -- neither / A / B / both → neither
  (false, false, true, false), -- neither / A / B / both → A
  (false, false, true, false), -- neither / A / B / both → B
  (true, false, true, true)] -- neither / A / B / both → both
def complete : Row → Bool := fun ⟨c, _, _, _⟩ => c
theorem complete_audit :
    extra complete rows = 0 ∧
    missing complete rows = 4 := by decide
def completeOrConflict : Row → Bool := fun ⟨c, k, _, _⟩ => (c || k)
theorem complete_or_conflict_audit :
    extra completeOrConflict rows = 1 ∧
    missing completeOrConflict rows = 0 := by decide
def completeOrRescueInConflict : Row → Bool := fun ⟨c, k, s, _⟩ => (c || (k && s))
theorem complete_or_rescue_in_conflict_audit :
    extra completeOrRescueInConflict rows = 0 ∧
    missing completeOrRescueInConflict rows = 0 := by decide
end RescuePolicy

namespace Forecast
-- Forecast independently supported
-- u = Uniformity warranted
-- l = Local test warranted
-- n = First of the two outcomes succeeds. Both candidate rules ignore it.
def rows : List Row := [
  (false, false, true, false), -- Past alone · success then success
  (false, false, true, false), -- Past alone · success then failure
  (false, false, false, false), -- Past alone · failure then success
  (false, false, false, false), -- Past alone · failure then failure
  (false, false, true, false), -- Circular rule · success then success
  (false, false, true, false), -- Circular rule · success then failure
  (false, false, false, false), -- Circular rule · failure then success
  (false, false, false, false), -- Circular rule · failure then failure
  (true, false, true, true), -- Uniform law · success then success
  (false, true, true, true), -- Local assay · success then success
  (false, true, true, true), -- Local assay · success then failure
  (true, true, true, true)] -- Both warrants · success then success
def uniform : Row → Bool := fun ⟨u, _, _, _⟩ => u
theorem uniform_audit :
    extra uniform rows = 0 ∧
    missing uniform rows = 2 := by decide
def uniformOrLocal : Row → Bool := fun ⟨u, l, _, _⟩ => (u || l)
theorem uniform_or_local_audit :
    extra uniformOrLocal rows = 0 ∧
    missing uniformOrLocal rows = 0 := by decide
end Forecast

namespace Obligation
-- No duty to act
-- r = All ideals refrain
-- g = Act impossible
-- m = Mixed ideals
def rows : List Row := [
  (true, true, false, true), -- refrain / refrain · ideal 1
  (true, true, false, true), -- refrain / refrain · ideal 2
  (true, true, false, true), -- refrain / refrain · ideal 1 and 2
  (false, false, false, false), -- act / refrain · ideal 1
  (true, false, false, true), -- act / refrain · ideal 2
  (false, false, true, true), -- act / refrain · ideal 1 and 2
  (true, false, false, true), -- refrain / act · ideal 1
  (false, false, false, false), -- refrain / act · ideal 2
  (false, false, true, true), -- refrain / act · ideal 1 and 2
  (false, false, false, false), -- act / act · ideal 1
  (false, false, false, false), -- act / act · ideal 2
  (false, false, false, false)] -- act / act · ideal 1 and 2
def allRefrain : Row → Bool := fun ⟨r, _, _, _⟩ => r
theorem all_refrain_audit :
    extra allRefrain rows = 0 ∧
    missing allRefrain rows = 2 := by decide
def allRefrainOrMixed : Row → Bool := fun ⟨r, _, m, _⟩ => (r || m)
theorem all_refrain_or_mixed_audit :
    extra allRefrainOrMixed rows = 0 ∧
    missing allRefrainOrMixed rows = 0 := by decide
end Obligation

-- Independent check on the rescue revision. a,b,c,d mark availability
-- of saving only A, only B, both, or neither. Every nonempty menu must
-- have a permissible choice. A plan is efficient iff no strict improvement exists.
namespace Rescue
def efficient (a b c d : Bool) : List Bool :=
  [a && !c, b && !c, c, d && !(a || b || c)]
def selectPlans (f : Row → Bool) (a b c d : Bool) : List Bool :=
  let k := a && b && !c
  [a && f (!b && !c, k, true, false),
   b && f (!a && !c, k, true, false),
   c && f (true, k, true, false),
   d && f (!(a || b || c), k, false, false)]
theorem selected_iff_efficient : ∀ a b c d : Bool,
    selectPlans RescuePolicy.completeOrRescueInConflict a b c d = efficient a b c d := by decide
theorem nonempty_selection : ∀ a b c d : Bool, (a || b || c || d) = true →
    true ∈ selectPlans RescuePolicy.completeOrRescueInConflict a b c d := by decide
theorem conflict_distinguishes_rules :
    selectPlans RescuePolicy.complete true true false false = [false,false,false,false] ∧
    selectPlans RescuePolicy.completeOrConflict true true false true = [true,true,false,true] ∧
    selectPlans RescuePolicy.completeOrRescueInConflict true true false true =
      [true,true,false,false] := by decide

-- Treat efficient rescue plans as the ideal alternatives. Check the proposed bridge for A.
-- Exchanging a and b gives the same test for B.
def noDuty (a b c d : Bool) : Bool :=
  let k := a && b && !c
  let onlyA := a && RescuePolicy.completeOrRescueInConflict (!b && !c, k, true, false)
  let onlyB := b && RescuePolicy.completeOrRescueInConflict (!a && !c, k, true, false)
  let both := c && RescuePolicy.completeOrRescueInConflict (true, k, true, false)
  let neither := d && RescuePolicy.completeOrRescueInConflict (!(a || b || c), k, false, false)
  let yes := onlyA || both
  let no := onlyB || neither
  Obligation.allRefrainOrMixed (!yes, !(a || c), yes && no, false)
theorem no_duty_iff_alternative : ∀ a b c d : Bool, (a || b || c || d) = true →
    noDuty a b c d = ((b && !c) || (d && !(a || b || c))) := by decide
end Rescue
end FiniteReadings

namespace TokenAttribution

inductive Act where | doubt | pain | playback deriving DecidableEq

-- A is the attribution of this single token at the first instant.
-- E x false means x exists now. E x true means x exists at the next instant.
-- The predicate E is independent of the type of possible subjects.
def covered (wide : Bool) (act : Act) : Prop :=
  act = .doubt ∨ (wide = true ∧ act = .pain)

def premises {S : Type} (i : S) (A : S → Prop) (E : S → Bool → Prop)
    (mine wide : Bool) (act : Act) : Prop :=
  (if mine then A i else ∃ x, A x) ∧
  (∀ x, A x → covered wide act → E x false)

def follows (mine wide later : Bool) (act : Act) : Prop :=
  ∀ (S : Type) (i : S) (A : S → Prop) (E : S → Bool → Prop),
    premises i A E mine wide act → E i later

theorem premises_satisfiable (mine wide : Bool) (act : Act) :
    premises () (fun _ => True) (fun _ _ => True) mine wide act := by
  cases mine <;> simp [premises]

theorem some_current_bearer (wide : Bool) (act : Act) (live : covered wide act)
    {S : Type} (i : S) (A : S → Prop) (E : S → Bool → Prop)
    (p : premises i A E false wide act) : ∃ x, E x false := by
  obtain ⟨x,h⟩ : ∃ x, A x := p.1
  exact ⟨x,p.2 x h live⟩

-- The countermodel assigns the act to the center iff ownership is supplied.
-- Only a covered attribution at the current instant forces existence.
theorem center_exists_iff (mine wide later : Bool) (act : Act) :
    follows mine wide later act ↔
    mine = true ∧ covered wide act ∧ later = false := by
  constructor
  · intro valid
    have ex := valid Bool true (fun x => x = mine)
      (fun x t => x = mine ∧ covered wide act ∧ t = false)
      ⟨by cases mine <;> simp, fun _ h live => ⟨h,live,rfl⟩⟩
    exact ⟨ex.1.symm,ex.2⟩
  · rintro ⟨rfl, live, rfl⟩ S i A E p
    exact p.2 i p.1 live

-- The explicit and background readings impose the same condition on cases.
-- The latter restricts the prior cases, then keeps those with the observation.
inductive Reading where | inference | performance | tacit
def broad : Reading → Bool
  | .performance => false
  | _ => true

def fits {S : Type} (i : S) (A : S → Prop) (E : S → Bool → Prop)
    (r : Reading) (mine useLaw : Bool) (act : Act) : Prop :=
  let observation := if mine then A i else ∃ x, A x
  let law := useLaw = true → ∀ x, A x → covered (broad r) act → E x false
  match r with
  | .tacit => law ∧ observation
  | _ => observation ∧ law

theorem reading_entails_iff (r : Reading) (mine useLaw later : Bool) (act : Act) :
    (∀ (S : Type) (i : S) (A : S → Prop) (E : S → Bool → Prop),
        fits i A E r mine useLaw act → E i later) ↔
    useLaw = true ∧ mine = true ∧ covered (broad r) act ∧ later = false := by
  cases useLaw
  · have h : fits () (fun _ => True) (fun _ _ => False) r mine false act := by
      cases r <;> cases mine <;> simp [fits]
    exact ⟨fun p => (p Unit () _ _ h).elim, fun p => by cases p.1⟩
  · simp only [true_and]
    rw [← center_exists_iff]
    cases r <;> simp [follows, fits, premises, and_comm]

end TokenAttribution

end Philosophy.Tests.ReadingExamples
