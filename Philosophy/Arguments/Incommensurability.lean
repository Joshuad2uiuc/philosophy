module

public import Philosophy.Arguments.Incommensurability.Readings
public import Philosophy.Arguments.Incommensurability.Comparison

/-!
# Kuhn — Scientific incommensurability

Preserve repeated application of the component kinds wherever a single target term is required.
-/

@[expose] public section
namespace Philosophy.Arguments.Incommensurability

namespace Revision

open Comparison Reconstruction

abbrev Code := Bool × Bool
def field : List Code := [(false,false),(false,true),(true,false),(true,true)]
def rename (x : Code) : Code := (!x.2,!x.1)
def cross (x : Code) : Code := (x.1,x.1 == x.2)
def equal (x y : Code) := x == y
def share (x y : Code) := (x.1 == y.1) || (x.2 == y.2)
def localUse (f : Code → Code) := ∀ x ∈ field, ∃ a, id x = a ∧ f x = f a
def whole (f : Code → Code) (rel : Code → Code → Bool) :=
  ∃ g, Applied id f g field ∧ Similarity rel rel g

theorem first (f : Code → Code) : localUse f := fun x _ => ⟨x,rfl,rfl⟩

theorem all_codes (x : Code) : x ∈ field := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem pair_map (f : Code → Code) (h : ∀ x, f (f x) = x) :
    Applied id f f field := by
  apply (Comparison.structure_of _ _ _ _ (fun x => ⟨x,all_codes _,rfl⟩)).mpr
  exact ⟨fun _ _ => rfl,fun x y e => (h x).symm.trans ((congrArg f e).trans (h y))⟩

theorem combined :
    whole rename equal ∧ whole cross equal := by
  exact ⟨⟨rename,pair_map _ (by simp only [Prod.forall]; decide),
      by simp only [Similarity,Prod.forall]; decide⟩,
    ⟨cross,pair_map _ (by simp only [Prod.forall]; decide),
      by simp only [Similarity,Prod.forall]; decide⟩⟩

def reusable (f : Code → Code) :=
  (∃ g h, Applied Prod.fst (fun x => (f x).1) g field ∧
          Applied Prod.snd (fun x => (f x).2) h field) ∨
  (∃ g h, Applied Prod.fst (fun x => (f x).2) g field ∧
          Applied Prod.snd (fun x => (f x).1) h field)

theorem tests : reusable rename ∧ ¬ reusable cross := by
  constructor
  · right
    exact ⟨Bool.not,Bool.not,by simp only [Applied,Prod.forall]; decide,
       by simp only [Applied,Prod.forall]; decide⟩
  · have noA := Comparison.blocks Prod.snd (fun x => (cross x).1) field
      (false,false) (true,false) (by decide) (by decide) rfl (by decide)
    have noB := Comparison.blocks Prod.snd (fun x => (cross x).2) field
      (false,false) (true,false) (by decide) (by decide) rfl (by decide)
    rintro (⟨_,h,_,p⟩|⟨_,h,_,p⟩)
    · exact noB ⟨h,p⟩
    · exact noA ⟨h,p⟩

theorem richer : whole rename share ∧ ¬ whole cross share := by
  refine ⟨⟨rename,pair_map _ (by simp only [Prod.forall]; decide),
    by simp only [Similarity,Prod.forall]; decide⟩,?_⟩
  rintro ⟨g,h,s⟩
  have x := (h (false,false) (false,false) (by decide)).mp rfl
  have y := (h (true,false) (true,false) (by decide)).mp rfl
  have same := s (false,false) (true,false)
  rw [← x,← y] at same
  contradiction

def split (f : Code → Code) :=
  ((∀ x y, x.1 = y.1 ↔ (f x).1 = (f y).1) ∧
   (∀ x y, x.2 = y.2 ↔ (f x).2 = (f y).2)) ∨
  ((∀ x y, x.1 = y.1 ↔ (f x).2 = (f y).2) ∧
   (∀ x y, x.2 = y.2 ↔ (f x).1 = (f y).1))

def table (a b c d : Code) (x : Code) :=
  if x.1 then (if x.2 then d else c) else (if x.2 then b else a)

theorem square (f : Code → Code) : Similarity share share f ↔ split f := by
  have four : ∀ a b c d : Code, Similarity share share (table a b c d) ↔
      split (table a b c d) := by
    simp only [Similarity,split,Prod.forall]
    decide +kernel
  have e : f = table (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) := by
    funext ⟨a,b⟩
    cases a <;> cases b <;> rfl
  rw [e]
  exact four _ _ _ _

theorem factor (a b : Code → Bool) (s : Bool → Code) (rep : ∀ i, a (s i) = i) :
    (∃ g, Applied a b g field) ↔ ∀ x y, a x = a y ↔ b x = b y := by
  constructor
  · rintro ⟨g,h⟩ x y
    rw [(h (a y) y (all_codes _)).mp rfl]
    exact h _ x (all_codes _)
  · intro h
    exact ⟨fun i => b (s i),fun i x _ => by simpa only [rep] using h x (s i)⟩

theorem returned (f : Code → Code) :
    Similarity share share f ↔ reusable f := by
  have l (b : Code → Bool) := factor Prod.fst b (fun i => (i,false)) (fun _ => rfl)
  have r (b : Code → Bool) := factor Prod.snd b (fun i => (false,i)) (fun _ => rfl)
  rw [square]
  unfold split reusable
  simp only [← l,← r]
  grind

def subset : List Code := [(false,false),(false,true)]

theorem partial_field :
    (∃ g, Applied id cross g subset ∧ Similarity share share g) ∧ ¬ whole cross share := by
  exact ⟨⟨fun x => (x.1,!x.2),by simp only [Applied,Prod.forall]; decide,
    by simp only [Similarity,Prod.forall]; decide⟩,richer.2⟩

theorem whole_reports (f : Code → Code) (h : Applied id f f field) :
    Faithful (terms id field) (terms f field) (fun a => .atom (f a)) :=
  (Comparison.reports _ _ _ _).mp h

-- Pronunciation, interpretation and classification are separate inputs.
def localMatch (say interpret classify : Code → Code) :=
  ∀ x ∈ field, interpret (say x) = classify x

theorem words :
    localMatch rename id rename ∧ localMatch cross id cross ∧
    ¬ localMatch rename id cross ∧ ¬ localMatch cross id rename := by
  unfold localMatch
  simp only [Prod.forall]
  decide

end Revision

end Philosophy.Arguments.Incommensurability
end
