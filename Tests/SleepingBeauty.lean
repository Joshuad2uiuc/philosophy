module

import Philosophy.Epistemology.SleepingBeauty.Pust

/-! A consumer of the three readings and local counterexamples. -/
namespace Tests.SleepingBeauty
open Philosophy.Epistemology.SleepingBeauty

/-- Recover the incompatible updates on one and the same waking table.
The proxy explains why the numerical rule can survive a change of content. -/
example :
    ∃ (a b : Table) (x y z : Odds),
      a.awake.Has 1 3 ∧ x.Has 1 2 ∧ b.awake.Has 1 2 ∧
      y.Has 2 3 ∧ z.Has 1 2 ∧ ¬y.Same z ∧
      Pust.ByProxy b 0 1 y ∧ ¬Pust.ByProxy b 0 1 z ∧
      ¬Pust.ByRestriction b 0 (.nowMonday 1) y := by
  obtain ⟨a,b,x,y,z,_,_,_,_,⟨_,third,fair,_⟩,⟨u,half,later,_⟩,revision,second,_⟩ :=
    Pust.three_policies
  have barrier := Pust.same_day (by decide : 0 < 1) u
  refine ⟨a,b,x,y,z,third,fair,half,later,second,?_,barrier.2.2.2.2.1,
    fun proxy => revision ((Pust.proxy_iff _ _).mp proxy),barrier.2.2.2.2.2⟩
  intro eq
  exact revision (Odds.transport (Odds.same_symm eq) u)

/-- Keep indifference and the two fair-coin verdicts while dropping
the Monday update. Neither of the original departures follows. -/
example :
    ∃ (v : Table) (later : Odds), v.Protocol ∧ v.Symmetry ∧
      v.awake.Has 1 2 ∧ later.Has 1 2 ∧ ¬v.Update later ∧
      ¬v.awake.Has 1 3 ∧ ¬later.Has 2 3 := by
  let v : Table := ⟨6,3,0,3⟩
  let later : Odds := ⟨5,5⟩
  have p : v.Protocol := by
    simp [v,Table.Protocol,Table.OpenDays,Table.onMonday,Table.onTuesday,Odds.total]
  have first : v.awake.Has 1 2 := by simp [v,Table.awake,Odds.Has,Odds.total]
  have second : later.Has 1 2 := by simp [later,Odds.Has,Odds.total]
  exact ⟨v,later,p,rfl,first,second,Pust.two_halves_require_revision p first second,
    by simp [v,Table.awake,Odds.Has,Odds.total],by simp [later,Odds.Has,Odds.total]⟩

/-- (1)–(5) conflict independently of equal mass for the tails centers. -/
example :
    ∃ (v : Table) (later : Odds), v.Protocol ∧ ¬v.Symmetry ∧
      v.awake.Has 1 2 ∧ later.Has 1 2 ∧ ¬v.Update later := by
  let v : Table := ⟨4,1,0,3⟩
  let later : Odds := ⟨1,1⟩
  have p : v.Protocol := by
    simp [v,Table.Protocol,Table.OpenDays,Table.onMonday,Table.onTuesday,Odds.total]
  have first : v.awake.Has 1 2 := by simp [v,Table.awake,Odds.Has,Odds.total]
  have second : later.Has 1 2 := by simp [later,Odds.Has,Odds.total]
  exact ⟨v,later,p,by simp [Table.Symmetry,v],first,second,
    Pust.two_halves_require_revision p first second⟩

/-- A null conditioning event cannot be used to certify any value. -/
example (later : Odds) : ¬(Table.mk 0 0 0 1).Update later := by
  intro h
  exact Nat.lt_irrefl 0 h.2.1

end Tests.SleepingBeauty
