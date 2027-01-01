module

public import Philosophy.Arguments.Assertion.Readings
public import Philosophy.Arguments.Assertion.Comparison

/-!
# Heidegger — Assertion and practical interpretation

Recoverability of a transmitted judgment suffices for information about its original task. Use
a response test to assess a change of task.
-/

@[expose] public section
namespace Philosophy.Arguments.Assertion

namespace Revision
open Comparison

open Reconstruction Account
def job (x y : Job) : Job := ⟨x.weight, y.limit⟩
def report (c : Channel) (x y : Job) := (info c x,y.limit)
abbrev Response := Job → Job → Bool
def repeatIt : Response := fun x _ => (info instruction x).1 == 1
def tryIt : Response := fun x y => rich (job x y)
def lost (a : Response) (s : Pair) :=
  ∃ x y, live s x ∧ live s y ∧ y.limit ≠ x.limit ∧ ¬correct (job x y) (a x y)

theorem old :
    predict detached instruction defaultPair = false ∧
    predict recipient instruction defaultPair = false ∧
    works instruction defaultPair :=
  ⟨reading_cases.2.1,delivery_cases.2.1,complete _ rfl _⟩

theorem possible :
    ∃ use : ((Nat × Option Nat) × Nat) → Bool,
      ∀ x y, live defaultPair x → live defaultPair y →
        correct (job x y) (use (report instruction x y)) := by
  refine ⟨fun z => decide (3 ≤ z.2), ?_⟩
  rintro x y (rfl | rfl) _ <;> rw [rich_exact] <;> rfl

theorem stale (x y : Job) :
    ¬correct (job x y) (repeatIt x y) ↔ rich (job x y) ≠ rich x := by
  rw [rich_exact]
  simp only [repeatIt,info,state,instruction]
  cases rich x <;> simp

theorem compare :
    lost repeatIt defaultPair ∧ ¬lost tryIt defaultPair := by
  constructor
  · exact ⟨trim,framing,.inl rfl,.inr rfl,by decide,(stale _ _).mpr (by decide)⟩
  · rintro ⟨_,_,_,_,_,h⟩
    exact h ((rich_exact _ _).mpr rfl)

def habitual : Response := fun _ y => decide (3 ≤ y.limit)

theorem mimic :
    (∀ x y, live defaultPair x → habitual x y = tryIt x y) ∧
    ¬lost habitual defaultPair ∧ lost habitual ⟨⟨4,2⟩,⟨4,3⟩⟩ := by
  have h : ∀ x y, live defaultPair x → habitual x y = tryIt x y := by
    rintro _ _ (rfl|rfl) <;> rfl
  refine ⟨h,?_,⟨⟨4,2⟩,⟨4,3⟩,.inl rfl,.inr rfl,by decide,?_⟩⟩
  · rintro ⟨x,y,l,_,_,b⟩
    rw [h _ _ l] at b
    exact b ((rich_exact _ _).mpr rfl)
  · rw [rich_exact]; decide

theorem unchanged (c : Channel) (s : Pair) :
    (∃ f : Nat × Option Nat → Bool,
      ∀ x, live s x → correct (job x x) (f (info c x))) ↔
      predict recipient c s = false := (usable _ _).symm

theorem renew (x y : Job) :
    (tryIt x x = repeatIt x x) ∧ correct (job x y) (tryIt x y) := by
  refine ⟨?_,(rich_exact _ _).mpr rfl⟩
  change rich x = ((rich x).toNat == 1)
  cases rich x <;> rfl

def supports (c : Channel) (limit : Nat) :=
  ∃ f : ((Nat × Option Nat) × Nat) → Bool,
    ∀ x, x.limit = 4 → correct (job x ⟨0,limit⟩) (f (report c x ⟨0,limit⟩))

theorem hidden :
    ¬supports instruction 2 ∧ (∀ l, supports property l) ∧
    (∀ k, habitual ⟨2,4⟩ ⟨0,k⟩ = habitual ⟨3,4⟩ ⟨0,k⟩) ∧
    tryIt ⟨2,4⟩ ⟨0,2⟩ ≠ tryIt ⟨3,4⟩ ⟨0,2⟩ := by
  refine ⟨?_,fun _ => ⟨fun z => decide (z.1.1 ≤ z.2),
    fun _ _ => (rich_exact _ _).mpr rfl⟩,fun _ => rfl, by decide⟩
  rintro ⟨f,h⟩
  have a := (rich_exact _ _).mp (h ⟨2,4⟩ rfl)
  have b := (rich_exact _ _).mp (h ⟨3,4⟩ rfl)
  exact Bool.noConfusion (Eq.trans a b.symm)

end Revision

end Philosophy.Arguments.Assertion
end
