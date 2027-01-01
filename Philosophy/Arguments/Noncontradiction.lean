module

public import Philosophy.Arguments.Noncontradiction.Readings
public import Philosophy.Arguments.Noncontradiction.Comparison

/-!
# Aristotle — Noncontradiction

Use privation for a supported absence where possession is due, withhold it under contrary
affirmative support.
-/

@[expose] public section
namespace Philosophy.Arguments.Noncontradiction

namespace Revision

open Reconstruction Comparison

def pair (opposite : Value → Prop) (p : Value) :=
  (p.yes = true ∨ opposite p) ∧ ¬ (p.yes = true ∧ opposite p)

def covers (v : View) (kind : Bool) (opposite : Value → Prop) :=
  ∀ {A : Type} (r : A → A → Prop) m d, admits v kind r m d →
    ∀ x, Answered (m x) → pair opposite (m x)

def simple (_due : Bool) (p : Value) := p.no = true
def blind (due : Bool) (p : Value) := due = true ∧ p.no = true ∧ p.yes ≠ true

theorem ordinary (v : View) (k due : Bool) :
    covers v k (simple due) ↔ v k = true := by
  rw [← Comparison.boundary_of_use]
  constructor
  · intro h A r m d a x y n
    exact (h r m d a x (.inl y)).2 ⟨y,n⟩
  · intro b A r m d a x h
    exact ⟨h,fun q => b r m d a x q.1 q.2⟩

theorem inherited (d : Bool) :
    ¬ covers restricted false (simple d) ∧ covers exclusion false (simple d) := by
  simp [ordinary,restricted,exclusion]

theorem eligibility (v : View) (k due : Bool) :
    covers v k (blind due) ↔ due = true := by
  constructor
  · intro h
    have ok : admits v k (@Eq Bool) (fun _ => negative) (fun _ => negative) :=
      ⟨fun _ => rfl,fun _ => rfl,fun _ h _ _ => h,fun _ x _ => ⟨x,rfl,rfl⟩⟩
    rcases (h Eq _ _ ok true (.inr rfl)).1 with y|n
    · contradiction
    · exact n.1
  · intro e A r m d _ x a
    refine ⟨?_,fun h => h.2.2.2 h.1⟩
    by_cases y : (m x).yes = true
    · exact .inl y
    · exact .inr ⟨e,a.resolve_left y,y⟩

theorem returned (p : Value) (consistent : ¬ Glut p) :
    pair (blind true) p ↔ Answered p ∧ ¬ Glut p := by
  have eq : blind true p ↔ p.no = true :=
    ⟨fun h => h.2.1,fun n => ⟨rfl,n,fun y => consistent ⟨y,n⟩⟩⟩
  simp only [pair,eq,Answered,Glut]

def absence (p : Value) := p.yes ≠ true

theorem silence :
    (∀ p, pair absence p) ∧
    (∀ p, Answered p → (absence p ↔ blind true p)) ∧
    ¬ pair (blind true) neither := by
  refine ⟨?_,?_,?_⟩
  · intro p
    exact ⟨Classical.em _,fun h => h.2 h.1⟩
  · intro p h
    exact ⟨fun n => ⟨rfl,h.resolve_left n,n⟩,fun b => b.2.2⟩
  · simp [pair,blind,neither]

theorem overlap :
    covers persistent true (blind true) ∧ ¬ bars persistent true ∧
    pair (blind true) both ∧ Glut both ∧ ¬ pair (simple true) both := by
  refine ⟨(eligibility _ _ _).mpr rfl,Comparison.initial.1,?_,⟨rfl,rfl⟩,?_⟩
  · exact ⟨.inl rfl,fun h => h.2.2.2 rfl⟩
  · exact fun h => h.2 ⟨rfl,rfl⟩

theorem unqualified :
    ¬ pair (fun p => True ∧ p.no = true) both ∧
    ¬ pair (blind false) negative ∧ pair (blind true) negative :=
  ⟨fun h => h.2 ⟨rfl,True.intro,rfl⟩,by simp [pair,negative,blind],by simp [pair,negative,blind]⟩

end Revision

end Philosophy.Arguments.Noncontradiction
end
