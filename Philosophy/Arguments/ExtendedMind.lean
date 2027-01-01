module

public import Philosophy.Arguments.ExtendedMind.Readings
public import Philosophy.Arguments.ExtendedMind.Comparison

/-!
# Clark and Chalmers — The extended mind

A unique answer must be credited on each route that can govern a visit. At least one route must
be present.
-/

@[expose] public section
namespace Philosophy.Arguments.ExtendedMind

namespace Revision
open Comparison

open Reconstruction Rule
-- Old test applied to the corrected page alone, regardless of route.
def correction (n : Nat) := supplied n [.museum] true
theorem separate (n : Nat) :
    ¬ credit past (correction n) n ∧ credit delegated (correction n) n ∧
    credit delegated (record n true) n := by
  simp [correction,delegation,self_case]

structure Store where
  get : Bool → File
  mayControl : Bool → Prop
def edited (old new : Nat) (priority : Bool) : Store :=
  ⟨fun i => if i then correction new else record old true,fun i => priority = false ∨ i = true⟩

def settled (r : Rule) (s : Store) (a : Nat) :=
  (∃ i, s.mayControl i) ∧ ∀ i, s.mayControl i → credit r (s.get i) a

theorem unique (r : Rule) (s : Store) {a b : Nat}
    (h : settled r s a) (k : settled r s b) : a = b := by
  obtain ⟨i,t⟩ := h.1
  exact Option.some.inj (((boundary ..).mp (h.2 i t)).1.symm.trans
    ((boundary ..).mp (k.2 i t)).1)

theorem resolve (old new : Nat) (priority : Bool) :
    settled delegated (edited old new priority) new ↔ priority = true ∨ old = new := by
  constructor
  · intro h
    cases priority
    · have k : credit delegated (record old true) new := h.2 false (.inl rfl)
      exact .inr (Option.some.inj (((boundary ..).mp (separate old).2.2).1.symm.trans
        ((boundary ..).mp k).1))
    exact .inl rfl
  intro k
  refine ⟨⟨true,.inr rfl⟩,?_⟩
  intro i z
  cases i
  · have e : old = new := by simp [edited] at z; simp [z] at k; exact k
    subst old
    exact (separate new).2.2
  exact (separate new).2.1

theorem probes :
    settled delegated (edited 53 51 true) 51 ∧ ¬settled delegated (edited 53 51 false) 51 := by
  simp [resolve]

theorem single_page (r : Rule) (f : File) (n : Nat) :
    settled r ⟨fun _ => f,fun _ => True⟩ n ↔ credit r f n := by
  simp [settled]

def bench (n : Nat) : Store := ⟨fun _ => ordinary n,fun _ => True⟩

theorem baseline (r : Rule) (n k : Nat) :
    settled r (bench n) k ↔ n = k := by
  rw [bench,single_page,credit,parity_criterion (distinct _),anchors,anchors]
  simp

theorem parity (r : Rule) (s : Store) (n : Nat) :
    Forced bench (settled r) s n ↔ settled r s n := by
  have e : Separates bench (settled r) := by
    intro a b h
    exact (baseline r a b).mp (by rw [h]; exact (baseline ..).mpr rfl)
  rw [parity_criterion e]
  constructor
  · intro h
    rw [h]
    exact (baseline ..).mpr rfl
  intro u
  funext i
  apply propext
  rw [baseline]
  exact ⟨unique r s u,fun k => k ▸ u⟩

def twoSources (n : Nat) (priority : Bool) : Store :=
  ⟨fun i => if i then correction n else olivia n, fun i => priority = false ∨ i = true⟩

theorem agreement (n : Nat) (p : Bool) :
    (∀ i, guide ((twoSources n p).get i).data = some n) ∧
    (Forced bench (settled delegated) (twoSources n p) n ↔ p = true) ∧
    Forced bench (settled transparent) (twoSources n p) n := by
  rw [parity, parity]
  constructor
  · intro i; cases i <;> rfl
  cases p <;> simp [settled,twoSources,correction,network,delegation]

end Revision

end Philosophy.Arguments.ExtendedMind
end
