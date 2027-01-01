module

public import Philosophy.Arguments.Utility.Readings
public import Philosophy.Arguments.Utility.Comparison

/-!
# Mill — The proof of utility

Use equal welfare units after calculating losses. Test the marginal changes in sacrifice
separately from equality at the proposed split.
-/

@[expose] public section
namespace Philosophy.Arguments.Utility

namespace Revision
open Comparison

open Reconstruction
def larger (xs : List Nat) := xs.sum + match xs with
  | [a,b] => max a b
  | _ => 0

theorem impartial : Standing larger := by
  constructor
  · intro u v x
    cases u with
    | nil =>
      cases v with
      | nil => simp [larger]
      | cons b v => cases v <;> simp [larger] <;> omega
    | cons a u =>
      cases u <;> cases v <;> simp [larger] <;> omega
  intro x y
  simp [larger]
  omega

-- c is A's additional loss, not the monetary amount.
def better (r : Score → Prop) (c : Nat) :=
  ∀ f, r f → f [9,9] > f [9-c,15]

theorem standing_rows : ¬better Standing 7 ∧ ¬better Standing 5 ∧
    floorBonus [9,9] > floorBonus [9-5,15] := by
  exact ⟨fun h => (by decide : ¬ larger [9,9] > larger [9-7,15]) (h _ impartial),
    fun h => (by decide : ¬ larger [9,9] > larger [9-5,15]) (h _ impartial),by decide⟩

theorem marginal (c : Nat) (k : c ≤ 9) (f : Score) (h : EqualUnits f) :
    f [9,9] > f [9-c,15] ↔ c > 6 := by
  have a := (Comparison.count f h (9-c) 9 c 6).2
  rwa [Nat.sub_add_cancel k] at a

theorem units (c : Nat) (k : c ≤ 9) : better EqualUnits c ↔ c > 6 :=
  ⟨fun a => (marginal c k _ live.2.2.1).mp (a _ live.2.2.1),
    fun u f h => (marginal c k f h).mpr u⟩

def bill (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bill a n + a n
def rising (a : Nat → Nat) := ∀ i j, i ≤ j → a i ≤ a j
def noSaving (a b : Nat → Nat) (x y : Nat) :=
  ∀ i, i+1 = y → b i ≤ a x

theorem shift {a b : Nat → Nat} (ha : rising a) (hb : rising b)
    (x y : Nat) (h : noSaving a b x y) (k : Nat) (l : k ≤ y) :
    bill a x + bill b y ≤ bill a (x+k) + bill b (y-k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have u := ih (by omega)
    have m := h (y-1) (by omega)
    have p := ha x (x+n) (by omega)
    have q := hb (y-(n+1)) (y-1) (by omega)
    rw [show y-n = y-(n+1)+1 by omega,bill] at u
    rw [show x+n.succ = x+n+1 by omega,bill]
    omega

theorem minimum {a b : Nat → Nat} (ha : rising a) (hb : rising b)
    (x y : Nat) :
    (∀ u v, u+v = x+y → bill a x + bill b y ≤ bill a u + bill b v) ↔
      noSaving a b x y ∧ noSaving b a y x := by
  constructor
  · intro h
    constructor
    · rintro i rfl
      have k := h (x+1) i (by omega)
      rw [bill,bill] at k
      omega
    rintro i rfl
    have k := h i (y+1) (by omega)
    rw [bill,bill] at k
    omega
  rintro ⟨p,q⟩ u v e
  by_cases l : x ≤ u
  · have z := shift ha hb x y p (u-x) (by omega)
    rwa [show x+(u-x) = u by omega,show y-(u-x) = v by omega] at z
  have z := shift hb ha y x q (v-y) (by omega)
  rw [show y+(v-y) = v by omega,show x-(v-y) = u by omega] at z
  omega

def marginalA (c : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 5
  | _ => c
def marginalB (_ : Nat) := 6
def fromTaxes (f : Score) (c x y : Nat) :=
  f [15 - bill (marginalA c) x, 15 - bill marginalB y]

theorem return_score (f : Score) (h : EqualUnits f) (c : Nat) (t : c ≤ 9) :
    (fromTaxes f c 2 1 > fromTaxes f c 3 0 ↔ 6 < c) ∧
    (fromTaxes f c 2 1 = fromTaxes f c 3 0 ↔ 6 = c) := by
  have k := Comparison.count f h (9-c) 9 c 6
  rw [Nat.sub_add_cancel t] at k
  unfold fromTaxes
  simp only [bill,marginalA,marginalB]
  rw [show 15 - (0+1+5+c) = 9-c by omega]
  exact ⟨k.2,k.1.trans eq_comm⟩

theorem application (c : Nat) (l : 5 ≤ c) :
    (∀ u v, u+v = 2+1 →
      bill (marginalA c) 2 + bill marginalB 1 ≤
      bill (marginalA c) u + bill marginalB v) ↔ 6 ≤ c := by
  have a : rising (marginalA c) := by
    intro i j t
    cases i with
    | zero => cases j with
      | zero => exact Nat.le_refl _
      | succ j => cases j <;> simp [marginalA] <;> omega
    | succ i =>
      cases i <;> cases j with
      | zero => omega
      | succ j => cases j <;> simp [marginalA] <;> omega
  rw [minimum a (show rising marginalB from fun _ _ _ => Nat.le_refl _)]
  simp [noSaving,marginalB,marginalA]

def breaks : Nat → Nat | 0 => 6 | 1 => 5 | _ => 0
theorem distant :
    noSaving (marginalA 7) breaks 2 1 ∧ noSaving breaks (marginalA 7) 1 2 ∧
    bill (marginalA 7) 0 + bill breaks 3 < bill (marginalA 7) 2 + bill breaks 1 := by
  simp [noSaving,breaks,marginalA,bill]

end Revision

end Philosophy.Arguments.Utility
end
