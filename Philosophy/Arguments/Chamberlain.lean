module

public import Philosophy.Arguments.Chamberlain.Readings
public import Philosophy.Arguments.Chamberlain.Comparison

/-!
# Nozick — Wilt Chamberlain

Ask whether closing equality requires departing from the settlement the parties had authorized.
-/

@[expose] public section
namespace Philosophy.Arguments.Chamberlain

namespace Revision
open Comparison
open Comparison.Reading

-- Settlement at closing adds one return for each assigned receipt.
def settled (gross : List Bool) (k : Nat) := gross ++ List.replicate k false
def overrideNeeded (r : Reading) (often : Bool) (margin : Nat) (gross : List Bool) (k : Nat) :=
  need r often margin (settled gross k)
def exposed (r : Reading) (gross : List Bool) (terms : Nat → Prop) :=
  ∃ k, terms k ∧ overrideNeeded r false 0 gross k

theorem inherited :
    need standing false 0 [true] ∧ need scheduled false 0 [true] :=
  ⟨Comparison.sale _,Comparison.sale _⟩

theorem outright (r : Reading) (often : Bool) (m : Nat) (s : List Bool) :
    overrideNeeded r often m s 0 ↔ need r often m s := by
  simp [overrideNeeded,settled]

theorem pooling (r : Reading) (often : Bool) :
    overrideNeeded r often 0 [true] 1 ↔ due r often 2 1 = true :=
  Comparison.restored r often

theorem tests :
    overrideNeeded scheduled false 0 [true] 0 ∧
    ¬overrideNeeded scheduled false 0 [true] 1 ∧
    overrideNeeded standing false 0 [true] 1 ∧
    balance (settled [true] 0) = 4 ∧ balance (settled [true] 1) = 3 :=
  ⟨(outright ..).mpr inherited.2,fun h => Bool.false_ne_true ((pooling ..).mp h),
    (pooling ..).mpr rfl,rfl,rfl⟩

theorem exception (terms : Nat → Prop) (one : ∀ k, terms k → k ≤ 1) :
    exposed scheduled [true] terms ↔ terms 0 := by
  refine ⟨?_,fun h => ⟨0,h,tests.1⟩⟩
  rintro ⟨k,h,u⟩
  have := one k h
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact h
  · exact (tests.2.1 u).elim

theorem restore_menu (r : Reading) (s : List Bool) :
    exposed r s (· = 0) ↔ need r false 0 s := by
  simp [exposed,outright]

structure Account where
  authorized : Nat
  actual : Nat
def recordOf (a : Account) := settled [true] a.actual
def observed (a : Account) (t : Nat) := balance ((recordOf a).take t)
def imposed (a : Account) := a.actual ≠ a.authorized
def feasible (k : Nat) := k ≤ 1
def equalEnd (a : Account) := within 0 (balance (recordOf a))
def claw : Account := ⟨0,1⟩
def agreed : Account := ⟨1,1⟩

theorem ledger :
    (∀ t, observed claw t = observed agreed t) ∧
    equalEnd claw ∧ equalEnd agreed ∧ imposed claw ∧ ¬imposed agreed ∧
    feasible 0 ∧ agreed.authorized ≠ 0 :=
  ⟨fun _ => rfl,by unfold equalEnd within; decide,by unfold equalEnd within; decide,
    by unfold imposed; decide,fun h => h rfl, Nat.zero_le _,Nat.one_ne_zero⟩

theorem force (k : Nat) (h : feasible k) :
    overrideNeeded scheduled false 0 [true] k ↔
      ∀ a, a.authorized = k → feasible a.actual → equalEnd a → imposed a := by
  constructor
  · intro t a e _ b same
    have x : k ≠ 1 := fun q => tests.2.1 (q ▸ t)
    have z : k = 0 := by unfold feasible at h; omega
    have zero : a.actual = 0 := by omega
    simp [equalEnd,recordOf,settled,within,balance,zero] at b
  · intro f
    unfold feasible at h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact tests.1
    · exact (ledger.2.2.2.2.1 (f agreed rfl (Nat.le_refl _) ledger.2.2.1)).elim

theorem rights :
    (∀ a, a.authorized = 0 → feasible a.actual → equalEnd a → imposed a) ∧
    ¬(∀ a, a.authorized = 1 → feasible a.actual → equalEnd a → imposed a) :=
  ⟨(force 0 (Nat.zero_le _)).mp tests.1,fun f => tests.2.1 ((force 1 (Nat.le_refl _)).mpr f)⟩

end Revision

end Philosophy.Arguments.Chamberlain
end
