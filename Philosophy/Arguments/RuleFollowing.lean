module

public import Philosophy.Arguments.RuleFollowing.Readings
public import Philosophy.Arguments.RuleFollowing.Comparison

/-!
# Kripke on Wittgenstein — Rule-following

Use ordinary counting for an assembled collection only where a link to intact counting is
warranted.
-/

@[expose] public section
namespace Philosophy.Arguments.RuleFollowing

namespace Revision

open Comparison Reconstruction

structure Practice where
  count : Arithmetic
  combine : Op

def record (p : Practice) :=
  laws p.count ∧ p.count.step 0 = 1 ∧ Through p.count.step 125 ∧ Low p.combine

def intact (p : Practice) (n : Nat) := generate p.count.step n
def sameCount (p : Practice) (x y : Nat) := p.combine x y = intact p (x+y)
def recount (p : Practice) := sameCount p 68 57

def conventional : Practice := ⟨standard,plus⟩
def deviant : Practice := ⟨standard,quus⟩

theorem grants : record conventional ∧ recount conventional ∧
    record deviant ∧ deviant.combine 68 57 = 5 ∧
    intact deviant 125 = 125 ∧
    (∀ x y, x < 57 → y < 57 → deviant.combine x y = conventional.combine x y) := by
  have h := ordinary
  exact ⟨⟨h.1,h.2.2.1,h.2.2.2.2.1 125,h.2.1⟩,rfl,
    ⟨h.1,h.2.2.1,h.2.2.2.2.1 125,free.1⟩,rfl,rfl,free.1⟩

def assumes (p : Practice) := p.combine = p.count.add

theorem local_rule (p : Practice) (h : record p) (a : assumes p) :
    p.combine 68 57 = 125 := by
  rw [show p.combine = p.count.add from a]
  exact enough h.1.1 h.2.1 h.2.2.1

theorem whole_fails :
    ∃ p, record p ∧ assumes p ∧ recount p ∧ p.combine ≠ plus := by
  obtain ⟨a,l,b,one,t,y,no⟩ := beyond
  refine ⟨⟨a,a.add⟩,⟨l,one,t,b⟩,rfl,?_,no⟩
  exact y.trans (counted one t 125 (Nat.le_refl _)).symm

theorem local_connection (p : Practice) (h : record p) (x y : Nat) (k : x+y ≤ 125) :
    p.combine x y = x+y ↔ sameCount p x y := by
  unfold sameCount intact
  rw [counted h.2.1 h.2.2.1 _ k]

theorem assembly :
    (∀ p, record p → recount p → p.combine 68 57 = 125) ∧
    ¬ (∀ p, record p → p.combine 68 57 = 125) :=
  ⟨fun p h t => (local_connection p h 68 57 (by decide)).mpr t,
    fun h => (by decide : 5 ≠ 125) (h deviant grants.2.2.1)⟩

theorem return_to_sum (p : Practice) (h : record p) (a : assumes p) :
    ∀ x y, x+y ≤ 125 → sameCount p x y := by
  intro x y k
  apply (local_connection p h _ _ k).mp
  rw [show p.combine = p.count.add from a]
  exact interval h.1.1 h.2.1 h.2.2.1 x y k

def pooled (p : Practice) :=
  ∀ x y z t, x+y = z+t → p.combine x y = p.combine z t

def reshuffle : Practice :=
  ⟨standard,fun x y => if x+y ≤ 112 then x+y else 5⟩

theorem aggregate :
    ¬ pooled deviant ∧ pooled reshuffle ∧ record reshuffle ∧
    reshuffle.combine 68 57 = 5 ∧ intact reshuffle 125 = 125 := by
  refine ⟨fun h => (by decide : 57 ≠ 5) (h 56 1 57 0 rfl),?_,
    ⟨ordinary.1,ordinary.2.2.1,ordinary.2.2.2.2.1 125,?_⟩,rfl,rfl⟩
  · intro x y z t eq
    simp [reshuffle,eq]
  · intro x y a b
    simp [reshuffle,show x+y ≤ 112 by omega]

theorem limit (n : Nat) :
    (∀ p, record p → pooled p → ∀ x y, x+y = n → p.combine x y = n) ↔ n ≤ 112 := by
  constructor
  · intro h
    have a := h reshuffle aggregate.2.2.1 aggregate.2.1 n 0 rfl
    simp [reshuffle] at a
    omega
  · intro h p r k x y t
    have e : x+y = min n 56 + (n-56) := by omega
    rw [k _ _ _ _ e,r.2.2.2 _ _ (by omega) (by omega)]
    omega

theorem one_bridge (p : Practice) (h : record p) (k : pooled p)
    (x y : Nat) (sum : x+y = 125) (link : sameCount p x y) :
    p.combine 68 57 = 125 := by
  rw [k 68 57 x y (by omega),(local_connection p h _ _ (by omega)).mpr link,sum]

end Revision

end Philosophy.Arguments.RuleFollowing
end
