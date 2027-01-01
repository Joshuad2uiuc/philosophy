module

public import Philosophy.Arguments.Cogito.Reasoning

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace Certainty

/-- Each accepted list supplies sufficient grounds for a currently grasped
final inference to divine nondeception. An independent warrant is optional. -/
structure State (P : Type) where
  route : List P → Prop
  independent : Prop
  live : P → Prop
  permitLive : Prop
  recalls : P → Prop
  wasClear : P → Prop

variable {P : Type} (s : State P)

def direct (p : P) := s.live p ∧ s.permitLive
def recalled (p : P) := s.recalls p ∧ s.wasClear p

/-- None marks knowledge of divine nondeception. Some p marks entitlement
to use p here. Only well-founded derivations count. -/
inductive Use : Option P → Prop where
  | given : s.independent → Use none
  | now (p : P) : direct s p → Use (some p)
  | secured (p : P) : Use none → (s.live p ∨ recalled s p) → Use (some p)
  | conclude (xs : List P) : s.route xs → (∀ p ∈ xs, Use (some p)) → Use none

def start := s.independent ∨ ∃ xs, s.route xs ∧ ∀ p ∈ xs, direct s p

theorem guarantee_iff : Use s none ↔ start s := by
  constructor
  · have inv : ∀ q, Use s q → start s ∨ ∃ p, q = some p ∧ direct s p := by
      intro q h
      induction h with
      | given h => exact Or.inl (Or.inl h)
      | now p h => exact Or.inr ⟨p,rfl,h⟩
      | secured _ _ _ ih =>
        rcases ih with ok | ⟨_,bad,_⟩
        · exact Or.inl ok
        · cases bad
      | conclude xs route _ ih =>
        left
        by_cases ok : start s
        · exact ok
        right
        refine ⟨xs,route,?_⟩
        intro p hp
        obtain ⟨q,e,d⟩ := (ih p hp).resolve_left ok
        cases e
        exact d
    intro h
    rcases inv none h with ok | ⟨_,bad,_⟩
    · exact ok
    · cases bad
  · rintro (known | ⟨xs,r,h⟩)
    · exact .given known
    · exact .conclude xs r fun p hp => .now p (h p hp)

theorem use_iff (p : P) : Use s (some p) ↔
    direct s p ∨ (start s ∧ (s.live p ∨ recalled s p)) := by
  constructor
  · intro h
    cases h with
    | now _ d => exact Or.inl d
    | secured _ g e => exact Or.inr ⟨(guarantee_iff s).mp g,e⟩
  · rintro (d | ⟨g,e⟩)
    · exact .now p d
    · exact .secured p ((guarantee_iff s).mpr g) e

inductive Item where | first | second | triangle | apparent
open Item

def trial (permit retained alternate attending : Prop) : State Item where
  route xs := xs = [first,second] ∨ (alternate ∧ xs = [first])
  independent := False
  live p := p = first ∨ (p = second ∧ retained) ∨ (p = triangle ∧ attending)
  permitLive := permit
  recalls _ := True
  wasClear p := p ≠ apparent

theorem routes (permit retained alternate attending : Prop) :
    Use (trial permit retained alternate attending) none ↔
      permit ∧ (retained ∨ alternate) := by
  rw [guarantee_iff]
  simp [start, trial, direct, or_and_right, and_assoc, exists_or]
  <;> grind

theorem controls (retained alternate attending : Prop) :
    let t := trial True retained alternate attending
    (Use t (some triangle) ↔ attending ∨ retained ∨ alternate) ∧
    ¬ Use t (some apparent) ∧
    (Use t (some second) ↔ retained ∨ alternate) := by
  let t := trial True retained alternate attending
  have h : start t ↔ retained ∨ alternate := by
    rw [← guarantee_iff, routes]
    simp
  change (Use t _ ↔ _) ∧ ¬ Use t _ ∧ (Use t _ ↔ _)
  simp only [use_iff, h]
  simp [t, trial, direct, recalled]
  <;> grind

def later (before : State Item) (retains : Prop) : State Item :=
  { trial True False False False with
    independent := Use before none ∧ retains
    route := fun _ => False
    live := fun _ => False }

theorem retention (permit retained alternate retains : Prop) :
    let t := later (trial permit retained alternate False) retains
    (Use t (some triangle) ↔ permit ∧ (retained ∨ alternate) ∧ retains) ∧
    ¬ Use t (some apparent) := by
  simp only [use_iff, start, direct, recalled, later]
  rw [routes]
  simp [trial, and_assoc]

end Certainty

end Philosophy.Arguments.Cogito
