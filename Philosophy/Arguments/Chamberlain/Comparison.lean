module

public import Philosophy.Arguments.Chamberlain.Reconstruction

/-!
# Nozick — Wilt Chamberlain

When does securing the chosen pattern require at least one involuntary restriction or
redistribution?
-/

@[expose] public section
namespace Philosophy.Arguments.Chamberlain

namespace Comparison

open Reconstruction
/-- true is a ticket, false a return. Balance is measured for the player. -/
inductive Reading | standing | terminal | scheduled
open Reading
def balance (events : List Bool) : Nat :=
  events.foldl (fun n pay => if pay then n + 1 else n - 1) 3
def within (margin units : Nat) := units ≤ 6 ∧ units ≤ 6 - units + margin ∧
  6 - units ≤ units + margin
def due (r : Reading) (often : Bool) (n t : Nat) :=
  match r with
  | standing => true
  | terminal => decide (t = n)
  | scheduled => often || decide (t = n)
def need (r : Reading) (often : Bool) (margin : Nat) (s : List Bool) :=
  ¬ ∀ t, t ≤ s.length → due r often s.length t = true →
    within margin (balance (s.take t))
def either (r : Reading) := need r false 0 [true] ∨ need r false 0 [true,false]
def both (r : Reading) := need r false 0 [true] ∧ need r false 0 [true,false]
theorem realization :
    EqualShares [3,3] ∧ Move [3,3] [4,2] ∧ Move [4,2] [3,3] ∧
    Move [4,2] [5,1] ∧ ¬ EqualShares [4,2] := by
  have a : Move [3,3] [4,2] := ticket 2 1 0 (by decide)
  exact ⟨by simp [EqualShares],a,reverse_move a,⟨by decide,[4,1],.later _ (.here ..),.here ..⟩,
    fun h => by have := h 2 (by simp); contradiction⟩

theorem terminal_due (r : Reading) (often : Bool) (n : Nat) :
    due r often n n = true := by cases r <;> simp [due]
theorem sale (r : Reading) : need r false 0 [true] := by
  intro safe
  have c := safe 1 (by decide) (terminal_due ..)
  exact (by decide : ¬ (4 ≤ 6 - 4 + 0)) c.2.1

theorem restored (r : Reading) (often : Bool) :
    need r often 0 [true,false] ↔ due r often 2 1 = true := by
  constructor
  · intro h
    cases g : due r often 2 1
    · exfalso
      apply h
      intro t n check
      change t ≤ 2 at n
      rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
      · simp [within,balance]
      · exact False.elim (Bool.false_ne_true (g.symm.trans check))
      simp [within,balance]
    · rfl
  intro due1 safe
  have c := safe 1 (by decide) due1
  exact (by decide : ¬ (4 ≤ 6 - 4 + 0)) c.2.1

theorem guaranteed (r : Reading) : either r := .inl (sale r)
theorem immediate :
    need standing false 0 [true,false] ∧ need standing true 0 [true,false] ∧ both standing :=
  ⟨(restored ..).mpr rfl,(restored ..).mpr rfl,sale _,(restored ..).mpr rfl⟩
theorem closing :
    ¬need terminal false 0 [true,false] ∧ ¬need terminal true 0 [true,false] ∧ ¬both terminal :=
  ⟨fun h => Bool.false_ne_true ((restored ..).mp h),
   fun h => Bool.false_ne_true ((restored ..).mp h),
   fun h => Bool.false_ne_true ((restored ..).mp h.2)⟩
theorem distinction :
    ¬need scheduled false 0 [true,false] ∧ need scheduled true 0 [true,false] ∧ ¬both scheduled :=
  ⟨fun h => Bool.false_ne_true ((restored ..).mp h),(restored ..).mpr rfl,
   fun h => Bool.false_ne_true ((restored ..).mp h.2)⟩

theorem room (r : Reading) : ¬need r true 2 [true] := by
  intro n
  apply n
  intro t l _
  change t ≤ 1 at l
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp [within,balance]
theorem over (r : Reading) : need r true 2 [true,true] := by
  intro safe
  exact (by decide : ¬(5 ≤ 6 - 5 + 2)) (safe 2 (by decide) (terminal_due ..)).2.1

/-- Keep at most one unit per ticket. Check the number retained at each due date. -/
def policy (r : Reading) (n width : Nat) (keep : Nat → Nat) :=
  keep 0 = 0 ∧
  (∀ i, i < n → keep i ≤ keep (i+1) ∧ keep (i+1) ≤ keep i + 1) ∧
  ∀ i, i ≤ n → due r true n i = true → 2 * keep i ≤ width
theorem required (r : Reading) (n width cost : Nat) :
    (∃ keep, policy r n width keep ∧ n - keep n ≤ cost) ↔ n - width / 2 ≤ cost := by
  constructor
  · rintro ⟨keep,h,b⟩
    have := h.2.2 n (Nat.le_refl n) (terminal_due ..)
    omega
  intro h
  refine ⟨fun i => min i (width / 2),⟨by simp,?_,?_⟩,?_⟩
  · intro i _
    dsimp
    omega
  · intro i _ _
    dsimp
    omega
  · dsimp
    omega
theorem enough (r : Reading) :
    ¬(∀ keep, policy r 2 2 keep → keep 2 = 0) ∧
    (∀ m, m ≤ 3 → (within 2 (3+m) ↔ 2*m ≤ 2)) := by
  constructor
  · intro all
    obtain ⟨f,a,b⟩ := (required r 2 2 1).mpr (by decide)
    rw [all f a] at b
    omega
  intro m h
  unfold within
  omega

def repairs (r : Reading) (often : Bool) (x y : Nat) :=
  x ≤ 1 ∧ y ≤ 2 - x ∧
  (due r often 2 1 = true → within 0 (4-x)) ∧
  (due r often 2 2 = true → within 0 (5-x-y))
theorem occasions (r : Reading) (often : Bool) :
    repairs r often 1 1 ∧
    ((∃ x y, repairs r often x y ∧ (x = 0 ∨ y = 0)) ↔ due r often 2 1 = false) ∧
    (∀ x y, repairs r often x y → x+y = 2) := by
  have terminalTime := terminal_due r often 2
  refine ⟨by simp [repairs,within],?_,?_⟩
  · constructor
    · rintro ⟨x,y,⟨a,b,c,d⟩,z⟩
      cases e : due r often 2 1
      · rfl
      have q := c e
      have p := d terminalTime
      unfold within at *
      omega
    · intro eq
      exact ⟨0,2,by simp [repairs,within,eq]⟩
  rintro x y ⟨a,b,_,d⟩
  have p := d terminalTime
  unfold within at p
  omega

/-- Relay controls, with refusal of direct trade, consent to both legs
    and verified room at the recipient held fixed. -/
def relay (advance full : Prop) := ¬full ∨ advance ∧ full
theorem fixed_menus (full : Prop) :
    (relay False full ↔ ¬full) ∧
    (relay True full ↔ ¬full ∨ full) ∧ ¬¬relay True full := by
  refine ⟨⟨fun h => h.elim id (fun x => x.1.elim),Or.inl⟩,
    ⟨fun h => h.imp id And.right,fun h => h.imp id (fun x => ⟨trivial,x⟩)⟩,?_⟩
  intro blocked
  exact blocked (.inl (fun h => blocked (.inr ⟨trivial,h⟩)))
theorem protection (full safe : Prop) (natural : relay True full → safe) :
    ¬¬safe := fun deny => (fixed_menus full).2.2 (fun can => deny (natural can))
theorem endpoint (full satisfies : Prop)
    (fails : relay True full → ¬satisfies) : ¬satisfies :=
  fun h => protection full (¬satisfies) fails (fun n => n h)

end Comparison

end Philosophy.Arguments.Chamberlain
end
