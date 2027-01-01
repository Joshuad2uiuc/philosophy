module

import Philosophy.Logic.Studies.Syllogisms

namespace SyllogismsTests
open Philosophy.Logic.Studies.Syllogisms

/- Only the middle term's witness is needed to conclude that
some reader is a borrower. -/
def registered (n : Nat) : Prop := n = 1
def reader (n : Nat) : Prop := 0 < n
def borrower (n : Nat) : Prop := n ≤ 3

example : SomeBoth reader borrower := by
  apply (Farabi.darapti_iff registered).mpr ⟨1, rfl⟩
  · intro n h
    change n = 1 at h
    subst n
    unfold borrower
    decide
  · intro n h
    change n = 1 at h
    subst n
    unfold reader
    decide

/- A rule covering only the actual pilot fails the uniform test. -/
example : ¬(∀ C A, Every C (fun _ : Bool => True) →
    Every (fun x : Bool => x = true) A → Every C A) := by
  intro h
  have test := Farabi.barbara_iff (fun _ : Bool => True) (fun x => x = true) ⟨true, rfl⟩
  exact Bool.false_ne_true ((test.mp h) false trivial)

/- The wider rule is satisfiable even when only one trainee is possible
in addition to the actual pilot and a third person cannot teach. -/
example : Every (fun x : Nat => x = 0) (fun x => x ≤ 1) := by
  apply Farabi.widened_barbara (actualB := fun x => x = 1) (possibleB := fun x => x ≤ 1)
  · exact ⟨⟨0, rfl⟩, fun _ eq => eq.symm ▸ Nat.zero_le 1⟩
  · refine ⟨⟨1, .inl rfl⟩, ?_⟩
    exact fun _ h => h.elim Nat.le_of_eq id

open Avicenna

example : ¬(∀ C, OnceEach C (fun _ t : Bool => t = true) →
    NotAlways C (fun _ _ => True)) := by
  obtain ⟨major, _, noConverse, _⟩ := sleeping_cat
  intro rule
  exact noConverse ((cesare_iff_conversion ..).mp (fun _ => rule) major)

example : NotAlways (fun (_ : Unit) (_ : Bool) => True) (fun _ t => t = true) ∧
    ¬Apart (fun (_ : Unit) (_ : Bool) => True) (fun _ t => t = true) := by
  obtain ⟨major, minor, _, _, noStrong⟩ := painted_sample
  exact ⟨qualified_cesare major minor, noStrong⟩

/- Restricting the description to the first time makes the stronger
minor true, even though the object can change colour later. -/
example : Apart (fun (_ : Unit) (t : Bool) => t = false) (fun _ t => t = true) := by
  obtain ⟨major, _⟩ := painted_sample
  exact while_cesare ⟨⟨(), false, rfl⟩, fun _ _ h => h⟩ major

end SyllogismsTests
