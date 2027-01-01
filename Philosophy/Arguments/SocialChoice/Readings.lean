module

public import Philosophy.Arguments.SocialChoice.Reconstruction

/-!
# Arrow — Social choice and impossibility

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SocialChoice

/-!
## Alternative premises

When two voters can tie, what forces society to consult the second voter on a first-voter tie
and stop if both tie?
-/

namespace Alternatives
open Reconstruction Reconstruction.Ranking Reconstruction.Examples Reconstruction.Examples.Candidate Reconstruction.Historical
universe u
variable {A : Type u}

abbrev Social (A : Type u) := Rule Bool A true true
def flat (A : Type u) : Profile Bool A true := fun _ => tied A

def Unopposed (F : Social A) : Prop :=
  ∀ P x y, (∀ j, (P j).ge x y) → (∃ j, (P j).over x y) → (F P).over x y

def FlatTest (F : Social A) : Prop := ∀ x y, (F (flat A)).ge x y

def sequenceRule (i : Bool) : Social A := fun P => refineBy (P i) (P (!i))
def fallback (i : Bool) (q : Ranking A true) : Social A :=
  fun P => refineBy (sequenceRule i P) q

theorem sequence_passes (i : Bool) :
    IIA (sequenceRule (A := A) i) ∧ Unopposed (sequenceRule (A := A) i) ∧
      FlatTest (sequenceRule (A := A) i) := by
  refine ⟨fun _ _ _ _ h => refine_over (h i) (h (!i)), ?_, fun _ _ => ⟨True.intro, fun _ => True.intro⟩⟩
  rintro P x y weakAll ⟨j,hj⟩ opp
  have h : j = i ∨ j = (!i) := by cases i <;> cases j <;> decide
  rcases h with rfl | rfl
  · exact hj opp.1
  exact hj (opp.2 (weakAll i))

theorem initial_counterexample :
    IIA (fallback false abc) ∧ Unopposed (fallback false abc) ∧
    Pareto (fallback false abc) ∧ (fallback false abc (flat Candidate)).over a b ∧
    ¬ ∃ i, fallback false abc = sequenceRule i := by
  have un : Unopposed (fallback false abc) :=
    fun P x y all some h => (sequence_passes false).2.1 P x y all some h.1
  have sep : (fallback false abc (flat Candidate)).over a b := by
    simp [over, fallback, flat, sequenceRule, refineBy, tied, abc, scored,
      Utility.induced, Utility.naturals]
  refine ⟨fun _ _ _ _ h => refine_over ⟨refine_over (h false) (h true), refine_over (h false).flip (h true).flip⟩ ⟨Iff.rfl, Iff.rfl⟩,
    un, fun P x y h => un P x y (fun i => weak (h i)) ⟨false,h false⟩, sep, ?_⟩
  rintro ⟨i,e⟩
  rw [e] at sep
  exact sep ((sequence_passes i).2.2 b a)

theorem residual_identified {F : Social A} (three : Three A) (ind : IIA F)
    (un : Unopposed F) : ∃ i, F = fallback i (F (flat A)) := by
  have par : Pareto F := fun P x y h => un P x y (fun j => weak (h j)) ⟨false,h false⟩
  have fin : FiniteVoters Bool := ⟨[false,true], by intro j; cases j <;> decide⟩
  obtain ⟨i,di⟩ := arrow three fin par ind
  refine ⟨i, ?_⟩
  funext P
  apply ranking_ext
  intro x y
  have both {a b : A} (h : (P i).ge a b) (k : (P (!i)).ge a b) :
      ∀ j, (P j).ge a b := by
    intro j
    have or : j = i ∨ j = (!i) := by cases i <;> cases j <;> decide
    rcases or with e | e <;> rw [e] <;> assumption
  by_cases a : (P i).ge x y
  · by_cases b : (P i).ge y x
    · by_cases c : (P (!i)).ge x y
      · by_cases d : (P (!i)).ge y x
        · have eq : ∀ j, Agree (P j) (flat A j) y x := by
            intro j
            simp [Agree, over, flat, tied, both a c j, both b d j]
          have same := (weak_iff_not_over (F P) x y).trans
            ((not_congr (ind P (flat A) y x eq)).trans (weak_iff_not_over _ _ _).symm)
          simpa [fallback, sequenceRule, refineBy, a,b,c,d] using same
        · have pos := weak (un P x y (both a c) ⟨!i,d⟩)
          simp [fallback, sequenceRule, refineBy, a,b,c,d,pos]
      · have neg := un P y x (both b (((P (!i)).total x y).resolve_left c)) ⟨!i,c⟩
        exact iff_of_false neg (fun h => c (h.1.2 b))
    · have pos := weak (di x y P b)
      simp [fallback, sequenceRule, refineBy, a,b,pos]
  exact iff_of_false (di y x P a) (fun h => a h.1.1)

theorem corrected_characterization {F : Social A} (three : Three A) :
    IIA F ∧ Unopposed F ∧ FlatTest F ↔ ∃ i, F = sequenceRule i := by
  constructor
  · rintro ⟨ind,un,flatTest⟩
    obtain ⟨i,h⟩ := residual_identified three ind un
    refine ⟨i, h.trans ?_⟩
    funext P
    apply ranking_ext
    intro x y
    exact ⟨fun t => t.1, fun t => ⟨t,fun _ => flatTest x y⟩⟩
  rintro ⟨i,rfl⟩
  exact sequence_passes i

theorem flat_alone_insufficient :
    Pareto (reverseTie (A := Candidate)) ∧ IIA (reverseTie (A := Candidate)) ∧
    FlatTest (reverseTie (A := Candidate)) ∧ ¬ Unopposed (reverseTie (A := Candidate)) := by
  refine ⟨pareto_does_not_give_positive.1, menu_equivalence.mp pareto_does_not_give_positive.2.1,
    fun _ _ => ⟨True.intro,fun _ => True.intro⟩, ?_⟩
  intro u
  let P := two (tied Candidate) abc
  have fav : (P true).over a b := by
    simp [P,two,over,abc,scored,Utility.induced,Utility.naturals]
  have all : ∀ i, (P i).ge a b := by
    intro i
    cases i
    · exact True.intro
    exact weak fav
  exact u P a b all ⟨true,fav⟩ ⟨True.intro,fun _ => weak fav⟩

def KeepTies (F : Social A) : Prop :=
  ∀ P x y, (∀ i, (P i).ge x y ∧ (P i).ge y x) → (F P).ge x y ∧ (F P).ge y x

theorem single_profile_test {F : Social A} (ind : IIA F) :
    FlatTest F ↔ KeepTies F := by
  constructor
  · intro t P x y h
    have agree : ∀ i, Agree (P i) (flat A i) x y := by
      intro i
      simp [Agree, over, flat, tied, (h i).1, (h i).2]
    exact ⟨(weak_iff_not_over _ _ _).mpr (fun z =>
      (ind P (flat A) y x (fun i => (agree i).flip)).mp z (t x y)),
      (weak_iff_not_over _ _ _).mpr (fun z => (ind P (flat A) x y agree).mp z (t y x))⟩
  exact fun h x y => (h (flat A) x y (fun _ => ⟨True.intro, True.intro⟩)).1

theorem responsive_witness :
    IIA (lexical (A := Candidate)) ∧ Unopposed (lexical (A := Candidate)) ∧
    KeepTies (lexical (A := Candidate)) ∧ ¬ DirectedIIA (lexical (A := Candidate)) ∧
    ∀ i, ¬ Exact (lexical (A := Candidate)) i := by
  have w := sequence_passes (A := Candidate) false
  exact ⟨w.1, w.2.1, (single_profile_test w.1).mp w.2.2, lexical_test.2.2.2⟩

end Alternatives

/-!
## Boundary case

If society ever chooses strictly while the primary voter is indifferent to everything, must a
second voter have lasting power over ties?
-/

namespace Boundary
open Reconstruction Reconstruction.Ranking Reconstruction.Examples Reconstruction.TieBreaking Reconstruction.Historical
variable {A I : Type} {F : Rule I A true true} {i : I}

def Flat (G : Rule I A true true) := ∀ x y, (G (fun _ => tied A)).ge x y
def Active (G : Rule I A true true) := ∃ P x y, (G P).over x y
def Seat (G : Rule I A true true) (d j : I) :=
  ∀ P x y, (P d).ge x y → (P d).ge y x → (P j).over x y → (G P).over x y
def AtTop (G : Rule I A true true) :=
  ∀ P x y, (G P).over x y → (G (fun j => place (P j) x True)).over x y

theorem top_test (par : Pareto F) : AtTop F :=
  fun _ _ _ won => par _ _ _ fun _ => place_high True.intro _ (different won).symm

theorem enough_top (ne : Nonempty I) (ii : IIA F) (free : ¬ Imposed F) (top : AtTop F) :
    Pareto F := by
  intro P x y h
  obtain ⟨i⟩ := ne
  have neq := (different (h i)).symm
  obtain ⟨Q,win⟩ : ∃ Q, (F Q).over x y := by
    apply Classical.byContradiction
    exact fun no => free ⟨y,x,neq,fun Q => Classical.byContradiction fun w => no ⟨Q,w⟩⟩
  exact (ii _ P x y (fun k => Agree.of_over (place_high True.intro y neq) (h k))).mp
    (top Q x y win)

theorem second_round (three : Three A) (fin : FiniteVoters I) (ii : IIA F)
    (top : AtTop (residual F i)) (free : ¬ Imposed (residual F i)) :
    ∃ j, j ≠ i ∧ Seat F i j := by
  classical
  have ir := residual_iia ii i
  have par := enough_top ⟨i⟩ ir free top
  obtain ⟨j,d⟩ := arrow three fin par ir
  refine ⟨j, ?_, ?_⟩
  · intro eq
    subst j
    obtain ⟨x,y,_,ne,_⟩ := three
    let good : Profile I A true := fun _ => place (tied A) x True
    let bad : Profile I A true := fun k => if k = i then place (tied A) y True else good k
    have win := d x y good (place_high True.intro y ne.symm)
    have lose := d y x bad (by simp only [bad, ite_true]; exact place_high True.intro x ne)
    have eqv := unaffected F i good bad (by intro k neq; simp [bad, neq])
    rw [← eqv] at lose
    exact asymm win lose
  intro P x y xy yx h
  apply (ii (abstain P i) P x y ?_).mp (d x y P h)
  intro k
  by_cases eq : k = i
  · subst k
    simp [abstain, Agree, over, tied, xy, yx]
  simp [abstain, eq, Agree]

def pull (r : Ranking A true) (f : A → A) : Ranking A true where
  ge x y := r.ge (f x) (f y)
  refl _ := r.refl _
  trans := fun h k => r.trans h k
  total _ _ := r.total _ _
  antisymm := by simp

def Win (G : Rule I A true true) (x y : A) := ∃ P, (G P).over x y

theorem move (ii : IIA F) (flat : Flat F) {x y : A} (win : Win F x y)
    (z : A) : (z ≠ y → Win F z y) ∧ (z ≠ x → Win F x z) := by
  classical
  obtain ⟨P,h⟩ := win
  have swap (f : A → A) (fx : f x = x) (fy : f y = y) :
      (F (fun k => pull (P k) f)).over x y :=
    (ii P (fun k => pull (P k) f) x y (by intro k; simp [Agree, over, pull, fx, fy])).mp h
  have equal (f : A → A) (a b : A) (e : f a = f b) :
      (F (fun k => pull (P k) f)).ge a b := by
    apply Classical.byContradiction
    intro no
    have same : ∀ k, Agree (pull (P k) f) (tied A) b a := by
      intro k
      simp [Agree, over, pull, e, (P k).refl, tied]
    exact (ii _ _ b a same).mp no (flat a b)
  constructor
  · intro ne
    let f : A → A := fun a => if a = z then x else a
    have fx : f x = x := by simp [f]
    have fy : f y = y := by simp [f, ne.symm]
    exact ⟨fun k => pull (P k) f, fun hyz => swap f fx fy ((F _).trans hyz
      (equal f z x (by simp [f])))⟩
  intro ne
  let f : A → A := fun a => if a = z then y else a
  have fx : f x = x := by simp [f, ne.symm]
  have fy : f y = y := by simp [f]
  exact ⟨fun k => pull (P k) f, fun hzx => swap f fx fy ((F _).trans (equal f y z (by simp [f])) hzx)⟩

theorem freedom (three : Three A) (ii : IIA F) (flat : Flat F) (act : Active F) :
    ¬ Imposed F := by
  obtain ⟨P,x,y,h⟩ := act
  rintro ⟨a,b,ne,imp⟩
  obtain ⟨z,zx,zb⟩ := three.third x b
  have xz := (move ii flat (x := x) (y := y) ⟨P,h⟩ z).2 zx
  have bz := (move ii flat xz b).1 zb.symm
  obtain ⟨Q,ba⟩ := (move ii flat bz a).2 ne
  exact ba (imp Q)

theorem inherit_top (pos : Positive F) : AtTop (residual F i) := by
  classical
  intro P x y h
  apply pos _ _ x y _ h
  intro j
  by_cases eq : j = i
  · subst j
    simp only [abstain, ite_true]
    exact ⟨fun _ e => e, fun _ e => e, fun _ _ _ _ => Iff.rfl⟩
  simp only [abstain, ite_eq_right eq]
  exact raise_top _ _

theorem single_win (three : Three A) (fin : FiniteVoters I) (ii : IIA F)
    (flat : Flat F) (pos : Positive F) :
    Active (residual F i) ↔ ∃ j, j ≠ i ∧ Seat F i j := by
  constructor
  · intro act
    have rf : Flat (residual F i) := by
      have eq : abstain (fun _ : I => tied A) i = (fun _ => tied A) := by
        funext k
        simp [abstain]
      intro x y
      simpa only [residual, eq] using flat x y
    exact second_round three fin ii (inherit_top pos) (freedom three (residual_iia ii i) rf act)
  rintro ⟨j,ne,seat⟩
  obtain ⟨x,y,_,xy,_⟩ := three
  let P : Profile I A true := fun _ => place (tied A) x True
  refine ⟨P,x,y,seat (abstain P i) x y ?_ ?_ ?_⟩
  · simp [abstain, tied]
  · simp [abstain, tied]
  simp only [abstain, ite_eq_right ne]
  exact place_high True.intro _ xy.symm

theorem lex_positive : Positive (lexical (A := A)) := by
  intro P Q x y r win lose
  have yx : (P false).ge y x := by
    apply Classical.byContradiction
    exact fun no => (r false).1 y no lose.1
  apply win
  refine ⟨yx, fun xy => ?_⟩
  apply Classical.byContradiction
  exact fun no => (r true).1 y no (lose.2 ((r false).2.1 y xy))

open Candidate
theorem priority_control :
    Positive (lexical (A := Candidate)) ∧ IIA (lexical (A := Candidate)) ∧ Flat (lexical (A := Candidate)) ∧
    Dictator (lexical (A := Candidate)) false ∧ Active (residual (lexical (A := Candidate)) false) ∧
    Seat (lexical (A := Candidate)) false true := by
  have flat : Flat (lexical (A := Candidate)) := fun _ _ => ⟨True.intro,fun _ => True.intro⟩
  have seat : Seat (lexical (A := Candidate)) false true :=
    fun _ _ _ xy _ win lose => win (lose.2 xy)
  have fin : FiniteVoters Bool := ⟨[false,true], by intro i; cases i <;> decide⟩
  exact ⟨lex_positive,lexical_iia,flat,first_decides,
    (single_win enough fin lexical_iia flat lex_positive).mpr ⟨true,by decide,seat⟩,seat⟩

def copy : Rule Bool Candidate true true := fun P => P false

theorem silent_control :
    Pareto copy ∧ Positive copy ∧ IIA copy ∧ Flat copy ∧ Dictator copy false ∧
    ¬ Active (residual copy false) ∧ ¬ Seat copy false true := by
  refine ⟨fun _ _ _ h => h false, fun _ _ _ y r => (r false).1 y,
    fun _ _ _ _ h => (h false).1, fun _ _ => True.intro, fun _ _ _ h => h, ?_, ?_⟩
  · rintro ⟨P,x,y,h⟩
    simp [residual, abstain, copy, over, tied] at h
  intro seat
  exact seat (two (tied Candidate) abc) a b True.intro True.intro (by
    simp [two,abc,scored,Utility.induced,Utility.naturals,over]) True.intro

theorem reverse_control :
    Pareto (reverseTie (A := Candidate)) ∧ IIA (reverseTie (A := Candidate)) ∧
    Flat (reverseTie (A := Candidate)) ∧ AtTop (reverseTie (A := Candidate)) ∧
    Active (residual (reverseTie (A := Candidate)) false) ∧
    ¬ AtTop (residual (reverseTie (A := Candidate)) false) ∧
    ¬ ∃ j, j ≠ false ∧ Seat (reverseTie (A := Candidate)) false j := by
  have par := pareto_does_not_give_positive.1
  have ii := menu_equivalence.mp pareto_does_not_give_positive.2.1
  have flat : Flat (reverseTie (A := Candidate)) := fun _ _ => ⟨True.intro, fun _ => True.intro⟩
  have active : Active (residual (reverseTie (A := Candidate)) false) := by
    refine ⟨two (tied Candidate) bac,a,b,?_⟩
    simp [residual,abstain,reverseTie,refineBy,tied,reversed,two,bac,scored,
      Utility.induced,Utility.naturals,over]
  have no : ¬ ∃ j, j ≠ false ∧ Seat (reverseTie (A := Candidate)) false j := by
    rintro ⟨j,ne,seat⟩
    cases j
    · exact ne rfl
    have win := seat (two (tied Candidate) abc) a b True.intro True.intro (by
      simp [two,abc,scored,Utility.induced,Utility.naturals,over])
    simp [reverseTie,refineBy,tied,reversed,two,abc,scored,Utility.induced,Utility.naturals,over] at win
  refine ⟨par,ii,flat,top_test par,active,?_,no⟩
  have fin : FiniteVoters Bool := ⟨[false,true], by intro i; cases i <;> decide⟩
  have rf : Flat (residual (reverseTie (A := Candidate)) false) := by
    intro x y
    simp [residual,abstain,reverseTie,refineBy,reversed,tied]
  exact fun top => no (second_round enough fin ii top (freedom enough (residual_iia ii false) rf active))
theorem alternative (three : Three A) (fin : FiniteVoters I) (ii : IIA F)
    (flat : Flat F) (pos : Positive F) (d : Dictator F i) :
    ¬ Exact F i ↔ ∃ j, j ≠ i ∧ Seat F i j := by
  rw [← single_win three fin ii flat pos]
  constructor
  · intro ne
    apply Classical.byContradiction
    intro quiet
    apply ne
    intro P x y
    rw [reconstruct ii d P]
    refine ⟨fun h => h.1, fun h => ⟨h,fun _ => ?_⟩⟩
    apply Classical.byContradiction
    exact fun no => quiet ⟨P,y,x,no⟩
  rintro ⟨P,x,y,h⟩ ex
  exact h ((ex (abstain P i) y x).mpr (by simp [abstain,tied]))

def fixed : Rule Bool Candidate true true := fun P => refineBy (P false) abc

theorem fixed_control :
    Positive fixed ∧ IIA fixed ∧ Dictator fixed false ∧
    Active (residual fixed false) ∧ ¬ Flat fixed ∧ ¬ Seat fixed false true := by
  refine ⟨?_,fun _ _ _ _ h => refine_over (h false) ⟨Iff.rfl,Iff.rfl⟩,
    fun _ _ _ h e => h e.1, ?_, ?_, ?_⟩
  · intro P Q x y r win lose
    have yx : (P false).ge y x := by
      apply Classical.byContradiction
      exact fun no => (r false).1 y no lose.1
    exact win ⟨yx,fun h => lose.2 ((r false).2.1 y h)⟩
  · refine ⟨two (tied Candidate) abc,a,b,?_⟩
    simp [residual,abstain,fixed,refineBy,tied,abc,scored,Utility.induced,Utility.naturals,over]
  · intro h
    have q := h b a
    simp [fixed,refineBy,tied,abc,scored,Utility.induced,Utility.naturals] at q
  intro h
  have q := h (two (tied Candidate) bac) b a True.intro True.intro (by
    simp [two,bac,scored,Utility.induced,Utility.naturals,over])
  simp [two,fixed,refineBy,tied,abc,scored,Utility.induced,Utility.naturals,over] at q

def lastReverse : Rule (Option Bool) Candidate true true := fun P =>
  refineBy (P none) (refineBy (P (some false)) (reversed (P (some true))))

theorem three_control :
    Dictator lastReverse none ∧ IIA lastReverse ∧ Flat lastReverse ∧
    Seat lastReverse none (some false) ∧ AtTop (residual lastReverse none) ∧
    ¬ Positive lastReverse := by
  refine ⟨fun _ _ _ h e => h e.1, ?_, fun _ _ => ⟨True.intro,fun _ =>
    ⟨True.intro,fun _ => True.intro⟩⟩, fun _ _ _ xy _ h e => h (e.2 xy).1, ?_, ?_⟩
  · intro P Q x y h
    exact refine_over (h none)
      ⟨refine_over (h (some false)) (h (some true)).flip,
       refine_over (h (some false)).flip (h (some true))⟩
  · apply top_test
    intro P x y h e
    exact h (some false) (by simpa [lastReverse,abstain,residual] using
      (e.2 (by simp [abstain,tied])).1)
  let P : Profile (Option Bool) Candidate true := fun j =>
    if j = some true then bac else tied Candidate
  let Q : Profile (Option Bool) Candidate true := fun j =>
    if j = some true then place bac a True else tied Candidate
  have rise : ∀ j, Rise (P j) (Q j) a := by
    intro j
    by_cases e : j = some true
    · simp only [P,Q,e,ite_true]
      exact raise_top _ _
    simp only [P,Q,ite_eq_right e]
    exact ⟨fun _ h => h,fun _ h => h,fun _ _ _ _ => Iff.rfl⟩
  have win : (lastReverse P).over a b := by
    simp [P,lastReverse,refineBy,over,tied,reversed,bac,scored,Utility.induced,Utility.naturals]
  intro pos
  apply pos P Q a b rise win
  exact ⟨True.intro,fun _ => ⟨True.intro,fun _ => weak (place_high True.intro b (by decide))⟩⟩

end Boundary

/-!
## Related arguments

Can two voters each control a comparison with the same preferred alternative?
-/

namespace Exchange
open Reconstruction Reconstruction.Ranking Reconstruction.Examples Reconstruction.Examples.Candidate Reconstruction.Historical
variable {A I : Type} {F : Rule I A true true}

theorem force (sizes : Three A) (fin : FiniteVoters I) (pa : Pareto F) (ii : IIA F)
    {x y : A} (ne : x ≠ y) {j : I} (right : Dictates F j x y) : Dictator F j := by
  classical
  obtain ⟨i, primary⟩ := arrow sizes fin pa ii
  by_cases e : i = j
  · exact e ▸ primary
  let P : Profile I A true := fun k => place (tied A) x (k = j)
  exact False.elim (asymm (right P (place_high rfl y ne.symm)) (primary y x P (place_low e y ne.symm)))

theorem historical (sizes : Three A) (fin : FiniteVoters I) (rise : Positive F)
    (menu : MenuIIA F) (free : ¬Imposed F) {x y z w : A} (ne : x ≠ y) (nz : z ≠ w)
    {i j : I} (one : Dictates F i x y) (other : Dictates F j z w) : i = j := by
  have pa := consequence_one ⟨i⟩ rise menu free
  have ii := menu_equivalence.mp menu
  exact unique_dictator sizes (force sizes fin pa ii ne one) (force sizes fin pa ii nz other)

abbrev Ballot := Profile Bool Candidate true
abbrev Edges := Ballot → Candidate → Candidate → Prop
def Paretian (R : Edges) := ∀ P x y, (∀ i, (P i).over x y) → R P x y
def Own (R : Edges) (i : Bool) (x y : Candidate) := ∀ P, (P i).over x y → R P x y
def Shared (R : Edges) := Own R false a b ∧ Own R true a c
def Available (R : Edges) := ∀ P (L : List Candidate), L ≠ [] →
  ∃ x ∈ L, ∀ y ∈ L, ¬R P y x
def Independent (R : Edges) := ∀ (P Q : Ballot) x y,
  (∀ i, Agree (P i) (Q i) x y) → (R P x y ↔ R Q x y)

theorem reverse_claim {R : Edges} (pa : Paretian R) (one : Own R false a b)
    (extra : Own R true c a) : ¬Available R := by
  let P := two abc bca
  have ab := one P (by intro h; change 2 ≤ 1 at h; omega)
  have ca := extra P (by intro h; change 1 ≤ 0 at h; omega)
  have bc := pa P b c (by
    intro i; cases i <;> intro h
    · change 1 ≤ 0 at h; omega
    · change 2 ≤ 1 at h; omega)
  intro all
  obtain ⟨x, _, top⟩ := all P [a,b,c] (by decide)
  cases x
  · exact top c (by simp) ca
  · exact top a (by simp) ab
  · exact top b (by simp) bc

theorem bilateral {R : Edges} (pa : Paretian R)
    (both : (Own R false a b ∧ Own R false b a) ∧ (Own R true a c ∧ Own R true c a)) :
    ¬Available R := reverse_claim pa both.1.1 both.2.2

def minimal : Edges := fun P x y =>
  (∀ i, (P i).over x y) ∨ (x = a ∧ y = b ∧ (P false).over x y) ∨
  (x = a ∧ y = c ∧ (P true).over x y)
def reads (G : Rule Bool Candidate true true) : Edges := fun P x y => (G P).over x y
def Weak (R : Edges) (P : Ballot) (x y : Candidate) := ¬R P y x

theorem rights {R : Edges} :
    (Paretian R ∧ Shared R) ↔ ∀ P x y, minimal P x y → R P x y := by
  constructor
  · rintro ⟨pa, one, other⟩ P x y (h|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩)
    · exact pa P x y h
    · exact one P h
    · exact other P h
  intro h
  exact ⟨fun P x y u => h P x y (.inl u),
    fun P u => h P a b (.inr (.inl ⟨rfl,rfl,u⟩)),
    fun P u => h P a c (.inr (.inr ⟨rfl,rfl,u⟩))⟩

-- Extend the strict edges to a transitive order without pair independence.
noncomputable def tier (P : Ballot) (x : Candidate) : Nat := by
  classical
  exact if x = a then 1 else if ∀ i, (P i).over x a then 2 else 0

noncomputable def complete : Rule Bool Candidate true true :=
  fun P => (P false).tiers (tier P)

theorem extends_all : ∀ P x y, minimal P x y → reads complete P x y := by
  classical
  intro P x y h
  have own {i : Bool} {z : Candidate} (az : (P i).over a z) : reads complete P a z := by
    have fails : ¬∀ k, (P k).over z a := fun all => asymm az (all i)
    apply higher
    simp only [tier, ite_eq_right (different az).symm, ite_eq_right fails]; simp
  rcases h with u | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · have monotone : tier P y ≤ tier P x := by
      by_cases ya : y = a
      · subst y
        simp [tier, different (u false), u]
      by_cases dom : ∀ i, (P i).over y a
      · have dom' : ∀ i, (P i).over x a := fun i => chain (u i) (dom i)
        simp [tier, different (dom' false), ya, dom, dom']
      simp only [tier, ite_eq_right ya, ite_eq_right dom]; omega
    rcases Nat.eq_or_lt_of_le monotone with eq | lt
    · exact (same_tier _ eq.symm).mpr (u false)
    exact higher _ lt
  · exact own h
  exact own h

theorem maximizer (r : Ranking Candidate true) (L : List Candidate) :
    L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, r.ge x y := by
  induction L with
  | nil => simp
  | cons z L ih =>
    intro _
    by_cases e : L = []
    · subst L; exact ⟨z, by simp, by simp [r.refl]⟩
    obtain ⟨x,hx,hi⟩ := ih e
    rcases r.total z x with zx|xz
    · refine ⟨z, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl|mem
      · exact r.refl _
      exact r.trans zx (hi y mem)
    refine ⟨x,by simp [hx], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|mem
    · exact xz
    exact hi y mem

theorem menu_witness :
    Paretian minimal ∧ Shared minimal ∧ Independent minimal ∧ Available minimal ∧
    ∀ P x y, (Weak minimal P x y ∧ ¬Weak minimal P y x ↔ minimal P x y) := by
  classical
  obtain ⟨pa, pow⟩ := (rights (R := minimal)).mpr (fun _ _ _ => id)
  refine ⟨pa, pow, ?_, ?_, ?_⟩
  · intro P Q x y h
    simp only [minimal, (h _).1]
  · intro P L ne
    obtain ⟨x,mem,hi⟩ := maximizer (complete P) L ne
    exact ⟨x, mem, fun y hy edge => extends_all P y x edge (hi y hy)⟩
  intro P x y
  exact ⟨fun h => Classical.byContradiction h.2,
    fun h => ⟨fun k => asymm (extends_all P x y h) (extends_all P y x k), fun k => k h⟩⟩

def Chain (R : Edges) :=
  ∀ P x y z, R P x y → R P y z → R P x z

def first := two cab bca
def second := two cba bac

theorem constrained {R : Edges} (pa : Paretian R) (own : Shared R) (tr : Chain R) :
    R first c b ∧ R second b c := by
  have ca := pa first c a (by
    intro i; cases i <;> intro h
    · change 2 ≤ 1 at h; omega
    · change 1 ≤ 0 at h; omega)
  have ab := own.1 first (by intro h; change 1 ≤ 0 at h; omega)
  have ba := pa second b a (by
    intro i; cases i <;> intro h
    · change 1 ≤ 0 at h; omega
    · change 2 ≤ 1 at h; omega)
  have ac := own.2 second (by intro h; change 1 ≤ 0 at h; omega)
  exact ⟨tr first c a b ca ab, tr second b a c ba ac⟩

theorem strict_cost {R : Edges} (pa : Paretian R) (own : Shared R) (tr : Chain R)
    (ok : Available R) : ¬Independent R := by
  obtain ⟨cb,bc⟩ := constrained pa own tr
  intro ii
  have same : ∀ i, Agree (first i) (second i) c b := by
    intro i; cases i
    · exact Agree.of_over (by intro h; change 2 ≤ 0 at h; omega)
        (by intro h; change 2 ≤ 1 at h; omega)
    exact Agree.flip (Agree.of_over (by intro h; change 2 ≤ 1 at h; omega)
        (by intro h; change 2 ≤ 0 at h; omega))
  have cb' := (ii first second c b same).mp cb
  obtain ⟨x,hx,top⟩ := ok second [b,c] (by decide)
  simp at hx
  rcases hx with rfl|rfl
  · exact top c (by simp) cb'
  exact top b (by simp) bc

theorem independence_cost :
    ¬Chain minimal ∧ Pareto complete ∧ Shared (reads complete) ∧ ¬IIA complete := by
  obtain ⟨pa, rightsM, ii, ok, _⟩ := menu_witness
  obtain ⟨ub, rightsB⟩ := rights.mpr extends_all
  refine ⟨fun tr => strict_cost pa rightsM tr ok ii, ub, rightsB,
    strict_cost ub rightsB (fun _ _ _ _ => chain) ?_⟩
  intro P L ne
  obtain ⟨x,hx,hi⟩ := maximizer (complete P) L ne
  exact ⟨x,hx,fun y hy e => e (hi y hy)⟩

def eligible (R : Edges) (P : Ballot) (x : Candidate) :=
  x ∈ [b,c] ∧ ∀ y ∈ [b,c], Weak R P x y

theorem lost_choices {R : Edges} (extension : ∀ P x y, minimal P x y → R P x y)
    (tr : Chain R) :
    (eligible minimal first b ∧ eligible minimal first c) ∧
    (eligible minimal second b ∧ eligible minimal second c) ∧
    ¬eligible R first b ∧ ¬eligible R second c := by
  obtain ⟨pa, own⟩ := rights.mpr extension
  obtain ⟨cb, bc⟩ := constrained pa own tr
  refine ⟨?_,?_,fun h => h.2 c (by simp) cb, fun h => h.2 b (by simp) bc⟩
  all_goals
    simp [eligible, Weak, minimal, first, second, two, over, cab, bca, cba, bac,
      scored, Utility.induced, Utility.naturals]

theorem free_of_pareto (pa : Pareto F) : ¬Imposed F := by
  rintro ⟨x,y,ne,all⟩
  exact pa (fun _ => place (tied A) y True) y x (fun _ => place_high trivial x ne)
    (all _)

theorem priority :
    Positive (lexical (A := Candidate)) ∧ MenuIIA (lexical (A := Candidate)) ∧
    ¬Imposed (lexical (A := Candidate)) ∧ Dictates (lexical (A := Candidate)) false a b ∧
    (∀ P : Ballot, (P false).ge a c → (P false).ge c a →
      (P true).over a c → (lexical P).over a c) ∧
    ¬Dictates (lexical (A := Candidate)) true a c := by
  refine ⟨?_, menu_equivalence.mpr lexical_iia, free_of_pareto lexical_pareto,
    first_decides a b, fun _ xy _ win lose => win (lose.2 xy), ?_⟩
  · intro P Q x y r win lose
    have yx : (P false).ge y x := by
      apply Classical.byContradiction
      exact fun no => (r false).1 y no lose.1
    apply win
    refine ⟨yx, fun xy => ?_⟩
    apply Classical.byContradiction
    exact fun no => (r true).1 y no (lose.2 ((r false).2.1 y xy))
  intro right
  have fin : FiniteVoters Bool := ⟨[false,true], by intro i; cases i <;> decide⟩
  exact Bool.noConfusion (unique_dictator enough first_decides
    (force enough fin lexical_pareto lexical_iia (by decide) right))

abbrev Triple := Rule (Option Bool) Candidate true true
def conditional (G : Triple) (i : Bool) (x y : Candidate) :=
  ∀ P : Profile (Option Bool) Candidate true, (P none).ge x y → (P none).ge y x →
    (P (some i)).over x y → (G P).over x y
def abstain (P : Ballot) : Profile (Option Bool) Candidate true
  | none => tied Candidate
  | some i => P i
def reduced (G : Triple) : Rule Bool Candidate true true := fun P => G (abstain P)
def imposedFallback : Triple := fun P => refineBy (P none) abc

theorem apparent :
    Positive imposedFallback ∧ MenuIIA imposedFallback ∧ ¬Imposed imposedFallback ∧
    Dictator imposedFallback none ∧ conditional imposedFallback false a b ∧
    conditional imposedFallback true a c ∧
    (∀ P Q, reduced imposedFallback P = reduced imposedFallback Q) ∧
    ¬Pareto (reduced imposedFallback) := by
  have d : Dictator imposedFallback none := fun _ _ _ h e => h e.1
  refine ⟨?_, menu_equivalence.mpr (fun _ _ _ _ h =>
    refine_over (h none) ⟨Iff.rfl,Iff.rfl⟩),
    free_of_pareto (fun P x y h => d x y P (h none)), d, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro P Q x y r win lose
    have yx : (P none).ge y x := by
      apply Classical.byContradiction
      exact fun no => (r none).1 y no lose.1
    exact win ⟨yx,fun h => lose.2 ((r none).2.1 y h)⟩
  · intro P xy _ _ loss
    have h := loss.2 xy
    change 2 ≤ 1 at h; omega
  · intro P xy _ _ loss
    have h := loss.2 xy
    change 2 ≤ 0 at h; omega
  intro pa
  exact pa (fun _ => cba) c a (by intro _ h; change 2 ≤ 0 at h; omega)
    ⟨trivial, fun _ => by change 0 ≤ 2; omega⟩

theorem residual_conflict {G : Triple} (ii : IIA G)
    (ab : conditional G false a b) (ac : conditional G true a c) :
    ¬Pareto (reduced G) := by
  have pair : IIA (reduced G) := by
    intro P Q x y h
    apply ii (abstain P) (abstain Q)
    intro i
    cases i with
    | none => exact ⟨Iff.rfl,Iff.rfl⟩
    | some j => exact h j
  have votes : FiniteVoters Bool := ⟨[false,true], by intro i; cases i <;> decide⟩
  intro pa
  have one : Dictates (reduced G) false a b := fun P => ab (abstain P) trivial trivial
  have two' : Dictates (reduced G) true a c := fun P => ac (abstain P) trivial trivial
  exact Bool.noConfusion (unique_dictator enough
    (force enough votes pa pair (by decide) one) (force enough votes pa pair (by decide) two'))

theorem flat_voter_silent (P : Ballot) (x y : Candidate) :
    ¬∀ i, (abstain P i).over x y := fun h => h none trivial

-- Sen's disjoint case. The fourth option is none.
abbrev Four := Option Candidate
def ballot4 (x y z w : Nat) : Ranking Four true :=
  Utility.induced Utility.naturals
    (fun | some .a => x | some .b => y | some .c => z | none => w)

theorem disjoint (R : Profile Bool Four true → Four → Four → Prop)
    (pa : ∀ P x y, (∀ i, (P i).over x y) → R P x y)
    (ab : ∀ P, (P false).over (some a) (some b) → R P (some a) (some b))
    (cd : ∀ P, (P true).over (some c) none → R P (some c) none) :
    ∃ P, ∀ x, ∃ y, R P y x := by
  let P := two (ballot4 2 1 0 3) (ballot4 0 3 2 1)
  refine ⟨P,?_⟩
  intro x
  cases x with
  | none => exact ⟨some c, cd P (by intro h; change 2 ≤ 1 at h; omega)⟩
  | some z =>
    cases z with
    | a =>
      refine ⟨none,pa P none (some a) ?_⟩
      intro i; cases i <;> intro h
      · change 3 ≤ 2 at h; omega
      · change 1 ≤ 0 at h; omega
    | b => exact ⟨some a, ab P (by intro h; change 2 ≤ 1 at h; omega)⟩
    | c =>
      refine ⟨some b,pa P (some b) (some c) ?_⟩
      intro i; cases i <;> intro h
      · change 1 ≤ 0 at h; omega
      · change 3 ≤ 2 at h; omega

theorem sensitivity :
    let P := two (tied Candidate) abc
    let Q := two (tied Candidate) cba
    P false = Q false ∧ (P true).over a c ∧ (Q true).over c a ∧
    (lexical P).over a c ∧ (lexical Q).over c a ∧
    (abstain (two abc abc) (some false)).over a b ∧
    (abstain (two abc abc) (some true)).over a c ∧
    (reduced imposedFallback (two abc abc)).over a b ∧
    (reduced imposedFallback (two abc abc)).over a c ∧
    reduced imposedFallback (two abc abc) = reduced imposedFallback (two cba cba) := by
  simp [two, lexical, over, reduced, imposedFallback, abstain, refineBy, tied, abc, cba,
    scored, Utility.induced, Utility.naturals]

end Exchange

end Philosophy.Arguments.SocialChoice
end
