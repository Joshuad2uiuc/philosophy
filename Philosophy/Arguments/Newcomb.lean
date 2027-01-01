module

public import Philosophy.Arguments.Newcomb.Readings
public import Philosophy.Arguments.Newcomb.Comparison

/-!
# Newcomb and Nozick — One box or two?

Identify the procedure that the examination can recognize before assigning a payoff to random
conduct.
-/

@[expose] public section
namespace Philosophy.Arguments.Newcomb

namespace Revision
open Comparison
open Reconstruction Reconstruction.Act Comparison.Rule

-- Two hundred equally weighted performances. Both candidates use each act 100 times.
def beats (f : Act → Nat) := 2*f both < f one + f both

theorem old :
    beats (finalOpaque policy false) ∧ beats (finalOpaque evidence false) ∧
    ∀ full, ¬beats (finalOpaque causal full) := by
  have h := (Comparison.free evidence false).1.mpr (by intro h; cases h)
  have g : finalOpaque policy false both < finalOpaque policy false one := Comparison.pre
  unfold beats
  refine ⟨by omega,by omega,?_⟩
  intro full
  have k := (Comparison.free causal full).2.mpr rfl
  omega

inductive Procedure | fixed (a : Act) | external | randomize
open Procedure
def awards (fullErrors : Nat) : Procedure → Nat
  | .fixed one => 198
  | .fixed both => 2
  | .external => 100
  | .randomize => 2*fullErrors

def small : Procedure → Nat
  | .fixed one => 0
  | .fixed both => 200
  | _ => 100

def receipts (fullErrors : Nat) (p : Procedure) :=
  1000000 * awards fullErrors p + 1000 * small p

theorem pure (k : Nat) (a : Act) : receipts k (.fixed a) = 2 * covered a := by
  cases a <;> simp only [receipts, awards, small] <;> decide

theorem external_draw (k : Nat) :
    receipts k external = covered one + covered both ∧
    receipts k (.fixed both) < receipts k external := by
  simp only [receipts, awards, small]
  decide

theorem timing :
    small external = small randomize ∧
    receipts 1 external = 200*500500 ∧ receipts 1 randomize = 200*10500 ∧
    receipts 1 (.fixed both) = 200*11000 ∧
    receipts 1 randomize < receipts 1 (.fixed both) ∧
    receipts 1 (.fixed both) < receipts 1 external := by
  unfold receipts small awards
  decide

theorem reversal (k : Nat) :
    receipts k (.fixed both) < receipts k randomize ↔ 2 ≤ k := by
  change 1000000 * 2 + 1000 * 200 < 1000000 * (2*k) + 1000 * 100 ↔ 2 ≤ k
  omega

structure Forecast where
  recognizes : Nat
  predictsOne : Nat
  predictsBoth : Nat
  size : recognizes + predictsOne + predictsBoth = 100

-- Dollars per two hundred trials, with one hundred of each act.
def randomPay (f : Forecast) :=
  f.recognizes * 1000 + f.predictsOne * 2001000 + f.predictsBoth * 1000

theorem split (f : Forecast) :
    randomPay f = receipts f.predictsOne randomize ∧
    (receipts 0 (.fixed both) < randomPay f ↔ 2 ≤ f.predictsOne) := by
  have h := f.size
  simp only [randomPay,receipts,awards,small]
  omega

def pro : Forecast := ⟨98,2,0,rfl⟩
def even : Forecast := ⟨98,1,1,rfl⟩
theorem errors :
    pro.recognizes = even.recognizes ∧
    receipts 0 (.fixed both) < randomPay pro ∧
    randomPay even < receipts 0 (.fixed both) ∧
    (∀ f : Forecast, 99 ≤ f.recognizes → randomPay f < receipts 0 (.fixed both)) := by
  refine ⟨rfl,by decide,by decide,?_⟩
  intro f a
  have h := f.size
  simp only [randomPay,receipts,awards,small]
  omega

theorem returns (k : Nat) :
    receipts k (.fixed both) < receipts k (.fixed one) ∧
    (∀ f, known f one < known f both) := by
  rw [pure,pure]
  exact ⟨Nat.mul_lt_mul_of_pos_left Comparison.pre (by decide),Comparison.fixed_box⟩

end Revision

end Philosophy.Arguments.Newcomb
end
