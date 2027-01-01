module

public import Philosophy.Arguments.SocialChoice.Reconstruction

/-!
# Arrow — Social choice and impossibility

Does Arrow's strict dictator have to leave any actual decision to a second voter?
-/

@[expose] public section
namespace Philosophy.Arguments.SocialChoice

namespace Comparison
open Reconstruction Reconstruction.Examples Reconstruction.Examples.Candidate Reconstruction.Ranking Reconstruction.TieBreaking

abbrev R := Ranking Candidate true
abbrev S := Rule Bool Candidate true true
abbrev P := Profile Bool Candidate true
def flat := tied Candidate
def common (f : S) := Dictator f false ∧ IIA f
def directed (f : S) := Dictator f false ∧ DirectedIIA f
def copy : S := fun p => p false
def tie (p : P) (x y : Candidate) := (p false).ge x y ∧ (p false).ge y x
def moves (f : S) (x y : Candidate) := ∃ p q, tie p x y ∧ p false = q false ∧ ¬Agree (f p) (f q) x y
def swing (f : S) := ∃ p q x y, tie p x y ∧ p false = q false ∧
    (p true).over x y ∧ (q true).over y x ∧ (f p).over x y ∧ (f q).over y x
def follows (f : S) := ∀ p x y, tie p x y → (p true).over x y → (f p).over x y
def matchAB (f : S) := ∃ p, tie p a b ∧ (p true).over a b ∧ (f p).over a b

theorem first_two {f : S} (h : common f) :
    Pareto f ∧ (∀ p, (p false).over a b → (p true).over b a → (f p).over a b) ∧
    ∀ p q x y, (∀ i, Agree (p i) (q i) x y) → Agree (f p) (f q) x y :=
  ⟨fun p x y k => h.1 x y p (k false),fun p hp _ => h.1 a b p hp,
   fun p q x y k => ⟨h.2 p q x y k,h.2 p q y x (fun i => (k i).flip)⟩⟩

theorem silent :
    directed copy ∧ common copy ∧ ¬follows copy ∧ ¬∃ x y, moves copy x y := by
  refine ⟨⟨fun _ _ _ h => h,fun _ _ _ _ h => h false⟩,
    ⟨fun _ _ _ h => h,fun _ _ _ _ h => (h false).1⟩,?_,?_⟩
  · intro h
    exact h (two flat abc) a b ⟨trivial,trivial⟩ (by
      simp [two,over,abc,scored,Utility.induced,Utility.naturals]) trivial
  rintro ⟨x,y,p,q,_,e,d⟩
  apply d
  simp [copy,e,Agree]

theorem fixed_output {f : S} (h : directed f) :
    common f ∧ ¬swing f ∧ ¬(∃ x y, moves f x y) ∧ ¬follows f ∧
      ¬matchAB f ∧ f (two flat flat) = flat := by
  have ex : f = copy := by funext p; exact ranking_ext (directed_exact h.2 h.1 p)
  rw [ex]
  refine ⟨silent.2.1,?_,silent.2.2.2,silent.2.2.1,?_,rfl⟩
  · rintro ⟨p,q,x,y,t,_,_,_,w,_⟩
    exact w t.2
  rintro ⟨p,t,_,w⟩
  exact w t.2

-- The first tie goes to a fixed partition a | bc, then to voter two.
def part := scored 1 0 0
def tiered : S := fun p => refineBy (p false) (refineBy part (p true))

theorem partition :
    common tiered ∧ swing tiered ∧ ¬follows tiered ∧ matchAB tiered ∧
      ¬moves tiered a b ∧ tiered (two flat flat) ≠ flat := by
  refine ⟨⟨fun _ _ _ h e => h e.1,
    fun _ _ _ _ h => refine_over (h false) ⟨refine_over ⟨Iff.rfl,Iff.rfl⟩ (h true),
      refine_over ⟨Iff.rfl,Iff.rfl⟩ (h true).flip⟩⟩,
    ⟨two flat abc,two flat cba,b,c,⟨trivial,trivial⟩,rfl,?_⟩,?_,
    ⟨two flat abc,⟨trivial,trivial⟩,?_⟩,?_,?_⟩
  · simp [two,tiered,refineBy,flat,tied,abc,cba,part,over,scored,Utility.induced,Utility.naturals]
  · intro h
    have w := h (two flat cba) b a ⟨trivial,trivial⟩ (by
      simp [two,cba,over,scored,Utility.induced,Utility.naturals])
    simp [tiered,two,refineBy,flat,tied,part,over,scored,Utility.induced,Utility.naturals] at w
  · simp [two,tiered,refineBy,flat,tied,abc,part,over,scored,Utility.induced,Utility.naturals]
  · rintro ⟨p,q,t,e,d⟩
    apply d
    simp [tiered,refineBy,part,Agree,over,scored,Utility.induced,Utility.naturals,e]
  intro e
  have w : (tiered (two flat flat)).over a b := by
    simp [two,tiered,refineBy,flat,tied,part,over,scored,Utility.induced,Utility.naturals]
  rw [e] at w
  exact w trivial

def delegated (f : S) := common f ∧ ∃ r s : R, f (two flat r) ≠ f (two flat s)

theorem characterization {f : S} (h : common f) :
    delegated f ↔ ∃ x y, moves f x y := by
  classical
  constructor
  · rintro ⟨_,r,s,d⟩
    apply Classical.byContradiction
    intro never
    apply d
    apply ranking_ext
    intro x y
    have k : Agree (f (two flat r)) (f (two flat s)) y x := by
      exact Classical.byContradiction fun no =>
        never ⟨y,x,two flat r,two flat s,⟨trivial,trivial⟩,rfl,no⟩
    exact (weak_iff_not_over _ _ _).trans
      ((not_congr k.1).trans (weak_iff_not_over _ _ _).symm)
  rintro ⟨x,y,p,q,t,e,d⟩
  refine ⟨h,p true,q true,?_⟩
  intro same
  have agr (z : P) (u : tie z x y) :
      Agree (f z) (f (two flat (z true))) x y := by
    apply (first_two h).2.2
    intro i
    cases i
    · simp [Agree,over,two,flat,tied,u.1,u.2]
    · simp [Agree,two]
  have k := agr p t
  rw [same] at k
  rw [tie,e] at t
  have j := agr q t
  exact d ⟨k.1.trans j.1.symm,k.2.trans j.2.symm⟩

theorem revision :
    delegated tiered ∧ (∀ f, delegated f → ∃ x y, moves f x y) ∧
    (∀ f, directed f → ¬delegated f) := by
  refine ⟨(characterization partition.1).mpr ?_,
    fun _ h => (characterization h.1).mp h,fun _ h d =>
      (fixed_output h).2.2.1 ((characterization d.1).mp d)⟩
  obtain ⟨p,q,x,y,t,e,_,_,w,l⟩ := partition.2.1
  exact ⟨x,y,p,q,t,e,fun k => asymm l (k.1.mp w)⟩

theorem compatible :
    (two abc cba false).over a b ∧ (two abc cba true).over b a ∧
    (∀ i, Agree (two abc cba i) (two cab bca i) a b) ∧
    (two abc cba false).over a c ∧ (two cab bca false).over c a := by
  simp [over,two,Agree,abc,cba,cab,bca,scored,Utility.induced,Utility.naturals]

noncomputable def residualOrder (r : R) : R := by
  classical
  exact if r.over b c ∨ r.over c b then abc else part
noncomputable def trigger : S := fun p => refineBy (p false) (residualOrder (p true))

theorem local_order (r : R) (x y : Candidate) :
    (residualOrder r).over x y ↔ (x = a ∧ y ≠ a) ∨
      (x = b ∧ y = c ∧ (r.over x y ∨ r.over y x)) := by
  unfold residualOrder
  split <;> cases x <;> cases y <;>
    simp_all [over,abc,part,scored,Utility.induced,Utility.naturals]

theorem trigger_test :
    delegated trigger ∧ ¬swing trigger := by
  constructor
  · refine ⟨⟨fun _ _ _ h e => h e.1,?_⟩,abc,flat,?_⟩
    · intro p q x y h
      have i (x y : Candidate) (k : Agree (p true) (q true) x y) :
          (residualOrder (p true)).over x y ↔ (residualOrder (q true)).over x y := by
        rw [local_order,local_order,k.1,k.2]
      exact refine_over (h false) ⟨i x y (h true),i y x (h true).flip⟩
    intro e
    have k (r : R) : (trigger (two flat r)).over b c ↔ (r.over b c ∨ r.over c b) := by
      change (¬(True ∧ (True → (residualOrder r).ge c b))) ↔ _
      simp [← show (residualOrder r).over b c = (¬ (residualOrder r).ge c b) from rfl,local_order]
    have f := (k abc).mpr (.inl (by simp [abc,over,scored,Utility.induced,Utility.naturals]))
    rw [e] at f
    exact ((k flat).mp f).elim (· trivial) (· trivial)
  rintro ⟨p,q,x,y,t,d,_,_,u,v⟩
  have one := (local_order (p true) x y).mp (fun w => u ⟨t.2,fun _ => w⟩)
  rw [tie,d] at t
  have two' := (local_order (q true) y x).mp (fun w => v ⟨t.1,fun _ => w⟩)
  grind
end Comparison

end Philosophy.Arguments.SocialChoice
end
