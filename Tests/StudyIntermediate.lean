module

import Philosophy.Logic.Studies.Intermediate

namespace Tests.StudyIntermediate

open Philosophy.Logic.Persistence Philosophy.Logic.Studies.Deduction
open Philosophy.Logic.Studies.Intermediate
open Form

-- Mark just the western successor. The root itself remains ordinary.
def later : Marking (sample [2, 0]) :=
  ⟨fun w => (sample [2, 0]).val w 0, (sample [2, 0]).grows 0⟩

example : ¬forces later bot Site.root ∧ ¬forces later (imp bot (atom 1)) Site.root :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (h Site.west (.inl rfl) rfl)⟩

-- At a fixed valuation a marked world can still support every formula.
def saturated : Model := { sample [] with val := fun _ _ => True, grows := fun _ _ => id }

example (p : Form) : forces (marked saturated) (imp bot p) Site.root :=
  (explosion_iff ..).mpr (fun _ _ _ _ => trivial) p

-- In ordinary models the decision is sufficient, including for a disjunction.
example (m : Model) (p q : Form) (w : m.W) (h : holds m (decision (disj p q)) w) :
    holds m (imp (deny (deny (disj p q))) (disj p q)) w := by
  apply (clear_iff _ _).mp
  apply (decision_cost (clear m) _ _ ((clear_iff _ _).mpr h)).mpr
  exact fun _ _ f => False.elim f

-- Two incomparable branches are already enough and three stages realize the bound.
example : ¬Compares (sample []) Site.root := by
  apply (least_fork ..).mpr
  exact ⟨Site.west, Site.east, .inl rfl, .inl rfl,
    (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
    fun h => h.elim (by intro e; cases e) (by intro e; cases e),
    fun h => h.elim (by intro e; cases e) (by intro e; cases e)⟩

-- In the diamond every valuation passes the weaker test, even on compounds.
example (s : Assignment diamond) :
    holds (interpret s) (decision (deny (conj (atom 0) (atom 1)))) Stage.start :=
  reunion.2.1 s _

-- Above one side of the diamond the futures form a line.
example : Compares diamond Stage.west := by
  apply (prelinear_iff ..).mpr
  rintro u v (bad | rfl | rfl) hv
  · cases bad
  · exact .inl hv
  · exact .inr (.inr (.inr rfl))

end Tests.StudyIntermediate
