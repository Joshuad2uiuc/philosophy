module

import Philosophy.Logic.Studies.Indeterminacy

open Philosophy.Logic.Studies.Indeterminacy

namespace VagueTests

open Vague Vague.Formula

example : Holds sample (disj (large 2) (neg (large 2))) ∧
    kleene sample (disj (large 2) (neg (large 2))) = .gap := by
  have h := borderline_excluded_middle sample 2 (by decide) (by decide)
  exact ⟨h.1, h.2.2.2⟩

example : ¬ Holds sample (implies (large 3) (large 2)) := direction_matters.2.1

example : ¬ ∃ n, ∀ c, sample.cuts.admits c → Transition c n :=
  (boundary_without_uniform_witness sample (by decide) (by decide)).2

end VagueTests

namespace TimeTests

open Time Time.Formula

def war : History := fun _ => true
def peace : History := fun _ => false

example : (through peace 0).admits war ∧ ¬ (through peace 1).admits war := by
  constructor
  · intro i h
    omega
  · intro h
    have bad := h 0 (by decide)
    contradiction

example : Unsettled (through war 0) (fun k => historical (tomorrow battle) k 0) :=
  (open_tomorrow war 0).2.2

example : ¬ Peircean (disj (tomorrow battle) (tomorrow (neg battle))) peace 0 :=
  (future_disjunction peace 0).2.1

example : Settled (yesterday (tomorrow battle)) war 1 ∧
    ¬ Settled (yesterday (tomorrow battle)) peace 1 ∧
    ¬ Peircean (yesterday (tomorrow battle)) war 1 :=
  ⟨(retrospective war 0).1.mpr rfl,
    fun h => Bool.noConfusion ((retrospective peace 0).1.mp h),
    (retrospective war 0).2⟩

end TimeTests
