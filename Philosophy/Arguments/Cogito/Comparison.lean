module

public import Philosophy.Arguments.Cogito.Reasoning

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace Comparison
open Reasoning
variable {s : Cartesian.Sorts}

/-- Removing the identity of the thinker changes the strongest immediate conclusion. -/
theorem anonymous {b : Case s} (law : major b)
    (someone : ∃ x, Cartesian.Thinks b.scene b.point.world b.point.time x) :
    ∃ x, b.domain b.point.world b.point.time x := by
  obtain ⟨x, h⟩ := someone
  exact ⟨x,law _ _ _ h⟩

theorem wrong_center :
    ∃ b : Case Cartesian.Tests.sig, major b ∧
      (∃ x, Cartesian.Thinks b.scene b.point.world b.point.time x) ∧ ¬present b := by
  let b := awake
  let c : Case Cartesian.Tests.sig := { b with point := {b.point with center := Cartesian.Tests.swapped.center} }
  exact ⟨c, awake_law, ⟨awake.point.center,own_thinks (b:=awake) Cartesian.Tests.awake_act.1⟩, fun h => by cases h.2.2⟩

/-- The proof can use the broader law without an explicit citation by the agent.
    This logical entailment does not give a psychological model of recognition. -/
theorem background {i : Info s} {a : Case s} (law : Fixes i a major) (mine : own a) :
    Fixes (learn i own) a present :=
  direct law.1 mine (fun b hb => Cartesian.inference_supports_performance (law.2 b hb))

/-- New test. Assume a genuine sensation has an agent. Can a prior leave
    that agent's existence unsettled? -/
theorem novel {i : Info s} {a : Case s} (law : Fixes i a major)
    {b : Case s} (kept : i b) (w : s.World) (t : s.Time) (x : s.Candidate)
    (e : s.Token) (feel : b.scene.mode w t e = .feel) (agent : b.scene.agent w t e x) :
    b.domain w t x := law.2 b kept w t x ⟨e,Or.inr feel,agent⟩

/- Codes 0..3 represent nested states of the justification, not levels
of confidence. 0 = no prior grasp, 1 = implicit only, 2 = explicit but
uncited, 3 = cited. Futures use two bits, 2 * exists + thinks.
Cited proofs are allowed as later demonstrations of an argument.
The ground and the correctly attributed live act are held fixed. -/
abbrev Reading := Fin 3
abbrev Item := Fin 4
def admitsItem (r : Reading) (a : Item) : Bool :=
  if r == 0 then a == 3 else if r == 1 then true else a != 0
def future (f : Reading) (b : Item) : Bool :=
  if f == 0 then b != 1 else if f == 1 then b == 3 else b == 0 || b == 3
def permits (r f : Reading) (a b : Item) := admitsItem r a && future f b
/-- Independent specification of the textual tests. In the full reading
a thinker may proceed tacitly, explicitly or by later citation. The next
moment can see cessation or continued thought. -/
def intended (a b : Item) : Bool :=
  [1,2,3].contains a && [0,3].contains b
theorem matches_intended_iff (r f : Reading) :
    (∀ a b, permits r f a b = intended a b) ↔ (r = 2 ∧ f = 2) := by
  revert r f
  decide

/-- 0 = reject the disputed case, 1 = leave open, 2 = require allowance.
Neutral cases count neither way. A prohibition overrides neutrality. -/
def want (g h : Reading) (a b : Item) : Bool :=
  (a != 0 || g == 2) && (b == 0 || b == 3 || (h == 2 && b == 2))
def ban (g h : Reading) (a b : Item) : Bool :=
  (a == 0 && g == 0) || b == 1 || (b == 2 && h == 0)
def agrees (g h r f : Reading) : Bool :=
  let all : List Item := [0,1,2,3]
  all.all fun a => all.all fun b =>
    if permits r f a b then !(ban g h a b) else !(want g h a b)
theorem sensitivity : ∀ g h r f : Reading, agrees g h r f =
    (((r == 1 && g != 0) || (r == 2 && g != 2)) &&
     ((f == 0 && h != 0) || (f == 2 && h != 2))) := by decide
def readings : List Reading := [0,1,2]
def items : List Item := [0,1,2,3]
/- Extend the winning policy. On a surviving branch with tacit grasp
alone at the first date, suppose the mind now attends to the universal
for the first time. The new observation is explicit assent after attention.
The Bool has no significance when the experiment is inapplicable. -/
def extended (requiresAssent : Bool) (a b : Item) (assent : Bool) : Bool :=
  permits 2 2 a b && (!(requiresAssent && a == 1 && b == 3) || assent)

theorem same_projection (requiresAssent : Bool) (a b : Item) :
    (∃ answer, extended requiresAssent a b answer = true) ↔ intended a b = true := by
  revert requiresAssent a b
  decide

theorem first_examination :
    extended false 1 3 false = true ∧ extended true 1 3 false = false ∧
    extended false 1 3 true = true ∧ extended true 1 3 true = true := by decide

/-- For any rule for the possible responses preserving the observed pairs,
the textual constraint on this test forces acceptance of assent, yet
does not tell us the mechanism of its acquisition. -/
theorem response_forced (rule : Item → Item → Bool → Prop)
    (preserve : ∀ a b, (∃ answer, rule a b answer) ↔ intended a b = true)
    (reject : ¬rule 1 3 false) : rule 1 3 true := by
  obtain ⟨answer,ok⟩ := (preserve 1 3).mpr rfl
  cases answer
  · exact (reject ok).elim
  · exact ok

end Comparison

end Philosophy.Arguments.Cogito
