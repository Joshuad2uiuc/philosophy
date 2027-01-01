module

public import Philosophy.Arguments.Conceivability.Readings
public import Philosophy.Arguments.Conceivability.Comparison

/-!
# Anselm and Gaunilo — The greatest conceivable being

Keep genuine noncontingency. Test a separate verbal possibility against genuine access before
using the modal inference.
-/

@[expose] public section
namespace Philosophy.Arguments.Conceivability

namespace Revision

open Comparison
variable {W : Type}

def localWords (v g : Frame W) (x : W) :=
  ∀ p, may v p x → fixed g p x → p x

def allWords (v g : Frame W) (x : W) :=
  ∀ p, (∀ y, may v p y) → (∀ y, fixed g p y) → p x

def genuine : Frame Bool := Eq
def words (i j : Bool) := i = j ∨ j = true

theorem inherited (_v : Frame Bool) :
    here genuine false ∧ everywhere genuine false ∧
    (∀ t, may genuine (fun _ => True) t ∧ fixed genuine (fun _ => True) t) := by
  have u := Comparison.transfer genuine false (fun _ => rfl)
  exact ⟨u.2.1,u.2.2.2.1,consistent _ u.1⟩

theorem local_test_word (v g : Frame W) (x : W) (h : g x x) :
    localWords v g x ↔ ∀ y, v x y → g x y := by
  constructor
  · intro a y t
    apply Classical.byContradiction
    intro n
    have e : x = y := a (fun z => z = y) ⟨y,t,rfl⟩
      (Or.inl (fun ⟨_,s,b⟩ => n (b ▸ s)))
    exact n (e ▸ h)
  · rintro b p ⟨y,t,e⟩ f
    exact (f.resolve_left (fun n => n ⟨y,b y t,e⟩)) x h

theorem copied :
    localWords genuine genuine false ∧ allWords genuine genuine false :=
  ⟨(inherited genuine).1,(inherited genuine).2.1⟩

def onlySecond (i : Bool) := i = true

theorem witness :
    (∀ y, may words onlySecond y) ∧
    (∀ y, fixed genuine onlySecond y) ∧ ¬onlySecond false ∧
    ¬may genuine onlySecond false := by
  refine ⟨fun _ => ⟨true,Or.inr rfl,rfl⟩,?_,by unfold onlySecond; decide,?_⟩
  · intro y
    cases y
    · exact Or.inl (by simp [may,genuine,onlySecond])
    · exact Or.inr (by simp [must,genuine,onlySecond])
  · simp [may,genuine,onlySecond]

theorem widened : ¬localWords words genuine false ∧ ¬allWords words genuine false := by
  obtain ⟨a,b,c,_⟩ := witness
  exact ⟨fun h => c (h _ (a false) (b false)),fun h => c (h _ a b)⟩

theorem class_test (v g : Frame W) (x : W) :
    allWords v g x ↔ ∃ z, ∀ y, v z y → Linked g x y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h (fun t => ¬Linked g x t) _ _ Linked.refl
    · intro z
      apply Classical.byContradiction
      intro miss
      exact no ⟨z,fun y t => Classical.byContradiction (fun a => miss ⟨y,t,a⟩)⟩
    · intro z
      by_cases u : may g (fun t => ¬Linked g x t) z
      · obtain ⟨w,e,a⟩ := u
        exact Or.inr (fun _ b c => a (.step c b e))
      · exact Or.inl u
  · rintro ⟨z,b⟩ p a f
    obtain ⟨w,e,t⟩ := a z
    have l := b w e
    clear e b
    induction l with
    | refl => exact t
    | @step i j k _ r s ih =>
      exact ih ((f k).resolve_left (fun n => n ⟨j,s,t⟩) i r)

theorem restore (g : Frame W) (x : W) :
    (localWords g g x ↔ here g x) ∧ (allWords g g x ↔ everywhere g x) :=
  ⟨Iff.rfl,Iff.rfl⟩

def carries (v g : Frame W) (phrase subject : W → Prop) (x : W) :=
  ∀ y, v x y → phrase y → ∃ z, g x z ∧ subject z

theorem interpretation (v g : Frame W) (phrase subject : W → Prop) (x : W)
    (h : g x x) (t : may v phrase x) (f : fixed g subject x) :
    subject x ↔ carries v g phrase subject x := by
  obtain ⟨y,b,q⟩ := t
  exact ⟨fun p _ _ _ => ⟨x,h,p⟩,fun a => (f.resolve_left (fun n => n (a y b q))) _ h⟩

theorem empty_words :
    (∀ y, may genuine (fun _ => True) y) ∧
    (∀ y, fixed genuine onlySecond y) ∧
    ¬carries genuine genuine (fun _ => True) onlySecond false ∧
    ¬onlySecond false := by
  exact ⟨fun y => ⟨y,rfl,trivial⟩,witness.2.1,
    fun c => witness.2.2.2 (c false rfl trivial),witness.2.2.1⟩

theorem source (v : Frame W) (x : W) (live : serial v) :
    (∀ y, may v (fun _ => True) y) ∧
    (∀ y, fixed v (fun _ => False) y) ∧
    Reconstruction.Maximal (reading (fun _ => False) x) Reconstruction.allUnits () ∧
    ¬ Reconstruction.Improve (reading (fun _ => False) x) Reconstruction.allUnits := by
  have a := Comparison.understanding (fun _ => False) x
  exact ⟨fun y => (consistent _ live y).1,fun _ => Or.inl (fun ⟨_,_,h⟩ => h),a.1,a.2.mp⟩

open Place
def grasp (i j : Place) := i = j ∨ (i = y ∧ j = x)
def utter (i j : Place) := grasp i j ∨ (i = x ∧ j = z)

theorem rescue :
    (∀ i, grasp i i) ∧ (∀ i j, grasp i j → utter i j) ∧
    ¬localWords utter grasp x ∧ allWords utter grasp x ∧
    (∃ p, (∀ i, may utter p i) ∧ (∀ i, fixed grasp p i)) ∧
    (∃ p, may grasp p y ∧ ¬p y) := by
  refine ⟨fun _ => Or.inl rfl,fun _ _ => Or.inl,?_,?_,
    ⟨fun _ => True, fun i => ⟨i,Or.inl (Or.inl rfl),trivial⟩,
      fun _ => Or.inr (fun _ _ => trivial)⟩,
    ⟨fun i => i = x,⟨x,Or.inr ⟨rfl,rfl⟩,rfl⟩,by decide⟩⟩
  · intro h
    have e := (local_test_word _ _ _ (Or.inl rfl : grasp x x)).mp h z (Or.inr ⟨rfl,rfl⟩)
    simp [grasp] at e
  · apply (class_test _ _ _).mpr
    refine ⟨y,fun t h => ?_⟩
    have e : grasp y t := h.resolve_right (fun s => Place.noConfusion s.1)
    exact .step .refl (Or.inr ⟨rfl,rfl⟩ : grasp y x) e

end Revision

end Philosophy.Arguments.Conceivability
end
