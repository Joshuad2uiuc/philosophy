module

public import Init

/-!
# Bolzano on deducibility relative to variable ideas

An element of S supplies a simultaneous substitution. A range selects
which substitutions are admissible. All propositions in both lists are
evaluated at the very same substitution. A list is verified jointly.

This is an extensional reconstruction of *Wissenschaftslehre* II §§154–155.
We work with denoting numerical terms and binary relations in the examples.
We do not identify Bolzano's ideas in themselves with these denotations or
model grounding. Fixing a relation can yield deducibility without showing
that the inference would hold for arbitrary relations.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Variation

variable {S : Type}

def verifies (ps : List (S → Prop)) (s : S) := ∀ p ∈ ps, p s

def compatible (allowed : S → Prop) (ps : List (S → Prop)) :=
  ∃ s, allowed s ∧ verifies ps s

def preserves (allowed : S → Prop) (ps qs : List (S → Prop)) :=
  ∀ s, allowed s → verifies ps s → verifies qs s

/-- Bolzano requires a joint verifying substitution as well as inclusion
of the collections of verifying substitutions. -/
def deducible (allowed : S → Prop) (ps qs : List (S → Prop)) :=
  compatible allowed (ps ++ qs) ∧ preserves allowed ps qs

theorem verifies_append (ps qs : List (S → Prop)) (s : S) :
    verifies (ps ++ qs) s ↔ verifies ps s ∧ verifies qs s := by
  simp [verifies, or_imp, forall_and]

theorem deducible_iff (allowed : S → Prop) (ps qs : List (S → Prop)) :
    deducible allowed ps qs ↔ compatible allowed ps ∧ preserves allowed ps qs := by
  constructor
  · rintro ⟨⟨s, ok, h⟩, all⟩
    exact ⟨⟨s, ok, ((verifies_append ..).mp h).1⟩, all⟩
  · rintro ⟨⟨s, ok, h⟩, all⟩
    exact ⟨⟨s, ok, (verifies_append ..).mpr ⟨h, all s ok h⟩⟩, all⟩

variable {wide narrow : S → Prop} {ps mid extra qs : List (S → Prop)}

/-- Compare II §155 no. 19. Fixing more ideas preserves the universal
part, but may remove every joint witness. -/
theorem restrict_iff (sub : ∀ s, narrow s → wide s)
    (d : deducible wide ps qs) :
    deducible narrow ps qs ↔ compatible narrow ps :=
  (deducible_iff ..).trans (and_iff_left (fun s h => d.2 s (sub s h)))

/-- Ordinary chaining uses the witness for the first deduction. -/
theorem chain (first : deducible wide ps mid) (second : deducible wide mid qs) :
    deducible wide ps qs :=
  (deducible_iff ..).mpr ⟨((deducible_iff ..).mp first).1,
    fun s ok h => second.2 s ok (first.2 s ok h)⟩

/-- Compare II §155 no. 24 and Poggiolesi's restricted cut. With new
premises in the second step, the two local witnesses can disagree.
This identifies the precise side condition in this reconstruction. -/
theorem cut_iff (first : deducible wide ps mid)
    (second : deducible wide (mid ++ extra) qs) :
    deducible wide (ps ++ extra) qs ↔ compatible wide (ps ++ extra) := by
  rw [deducible_iff]
  refine and_iff_left ?_
  intro s ok h
  obtain ⟨hp, he⟩ := (verifies_append ..).mp h
  exact second.2 s ok ((verifies_append ..).mpr ⟨first.2 s ok hp, he⟩)

namespace Order

/-- Three replaceable names and one uniformly interpreted relation sign. -/
structure Reading where
  x : Nat
  y : Nat
  z : Nat
  rel : Nat → Nat → Prop

def fixed (r : Nat → Nat → Prop) (v : Reading) := v.rel = r
def names := fixed Nat.lt
def unrestricted (_ : Reading) := True
def endpoints (a c : Nat) (v : Reading) := names v ∧ v.x = a ∧ v.z = c

def links : List (Reading → Prop) :=
  [fun v => v.rel v.x v.y, fun v => v.rel v.y v.z]

def shortcut : List (Reading → Prop) := [fun v => v.rel v.x v.z]

def transitive (v : Reading) :=
  ∀ x y z, v.rel x y → v.rel y z → v.rel x z

theorem links_iff (v : Reading) :
    verifies links v ↔ v.rel v.x v.y ∧ v.rel v.y v.z := by
  simp [links, verifies]

theorem shortcut_iff (v : Reading) :
    verifies shortcut v ↔ v.rel v.x v.z := by
  simp [shortcut, verifies]

/-- Transitivity alone leaves a vacuous possibility. At least one
two-step path must also exist in the fixed relation. -/
theorem fixed_iff (r : Nat → Nat → Prop) :
    deducible (fixed r) links shortcut ↔
      (∃ a b c, r a b ∧ r b c) ∧ (∀ a b c, r a b → r b c → r a c) := by
  rw [deducible_iff]
  constructor
  · rintro ⟨⟨v, eq, h⟩, all⟩
    have both := (links_iff v).mp h
    unfold fixed at eq
    rw [eq] at both
    refine ⟨⟨v.x, v.y, v.z, both⟩, ?_⟩
    intro a b c ab bc
    let reading : Reading := ⟨a, b, c, r⟩
    exact (shortcut_iff reading).mp (all reading rfl ((links_iff reading).mpr ⟨ab, bc⟩))
  · rintro ⟨⟨a, b, c, path⟩, law⟩
    refine ⟨⟨⟨a, b, c, r⟩, rfl, (links_iff _).mpr path⟩, ?_⟩
    intro v eq h
    have both := (links_iff v).mp h
    apply (shortcut_iff v).mpr
    unfold fixed at eq
    rw [eq] at both ⊢
    exact law _ _ _ both.1 both.2

theorem increasing : deducible names links shortcut :=
  (fixed_iff Nat.lt).mpr
    ⟨⟨0, 1, 2, Nat.lt_succ_self _, Nat.lt_succ_self _⟩, fun _ _ _ => Nat.lt_trans⟩

/-- The relation can vary if its transitivity is itself a premise. -/
theorem supplied_law :
    deducible unrestricted (transitive :: links) shortcut := by
  rw [deducible_iff]
  constructor
  · refine ⟨⟨0, 1, 2, Nat.lt⟩, trivial, ?_⟩
    simp [verifies, links, transitive]
    exact fun _ _ _ => Nat.lt_trans
  · intro v _ h
    have law : transitive v := h _ List.mem_cons_self
    have pair := (links_iff v).mp (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact (shortcut_iff v).mpr (law _ _ _ pair.1 pair.2)

/-- Varying less-than to immediate succession preserves both links
from zero to one to two and removes the shortcut. -/
theorem varying_relation :
    deducible names links shortcut ∧
    ¬deducible unrestricted links shortcut ∧
    deducible unrestricted (transitive :: links) shortcut := by
  refine ⟨increasing, ?_, supplied_law⟩
  intro d
  let next : Reading := ⟨0, 1, 2, fun x y => x + 1 = y⟩
  have impossible := (shortcut_iff next).mp
    (d.2 next trivial ((links_iff next).mpr ⟨rfl, rfl⟩))
  exact (by decide : (1 : Nat) ≠ 2) impossible

/-- A uniform middle term must fit strictly between both endpoints. -/
theorem room (a c : Nat) :
    deducible (endpoints a c) links shortcut ↔ a + 1 < c := by
  rw [restrict_iff (fun v h => h.1) increasing]
  constructor
  · rintro ⟨v, ⟨r, x, z⟩, pair⟩
    have h := (links_iff _).mp pair
    unfold names at r
    rw [r, x, z] at h
    exact Nat.lt_of_le_of_lt h.1 h.2
  · intro gap
    exact ⟨⟨a, a + 1, c, Nat.lt⟩, ⟨rfl, rfl, rfl⟩,
      (links_iff _).mpr ⟨Nat.lt_succ_self _, gap⟩⟩

/-- Each inequality admits a replacement on its own, even when no
single replacement satisfies both together. -/
theorem adjacent :
    deducible (endpoints 4 6) links shortcut ∧
    (∀ p ∈ links, compatible (endpoints 4 5) [p]) ∧
    preserves (endpoints 4 5) links shortcut ∧
    ¬deducible (endpoints 4 5) links shortcut := by
  refine ⟨(room ..).mpr (by decide), ?_, fun v h => increasing.2 v h.1,
    fun d => (Nat.lt_irrefl 5) ((room ..).mp d)⟩
  intro p hp
  simp [links] at hp
  rcases hp with rfl | rfl
  · exact ⟨⟨4, 5, 5, Nat.lt⟩, ⟨rfl, rfl, rfl⟩, by simp [verifies]⟩
  · exact ⟨⟨4, 4, 5, Nat.lt⟩, ⟨rfl, rfl, rfl⟩, by simp [verifies]⟩

end Order

namespace Cut

/-- One numeral is uniformly replaceable throughout. -/
def anyNumber (_ : Nat) := True
def lower (x : Nat) := 2 ≤ x
def positive (x : Nat) := 0 < x
def below (k x : Nat) := x < k
def small (x : Nat) := x = 1 ∨ x = 2

theorem first : deducible anyNumber [lower] [positive] := by
  rw [deducible_iff]
  refine ⟨⟨2, trivial, by simp [verifies, lower]⟩, ?_⟩
  simp only [preserves, verifies, List.mem_singleton, forall_eq, lower, positive]
  intro x _ h
  omega

theorem second (k : Nat) (lo : 2 ≤ k) (hi : k ≤ 3) :
    deducible anyNumber [positive, below k] [small] := by
  rw [deducible_iff]
  refine ⟨⟨1, trivial, ?_⟩, ?_⟩
  · simp [verifies, positive, below]
    omega
  · intro x _ h
    simp [verifies, positive, below] at h
    simp [verifies, small]
    omega

/-- Both component deductions work at each bound. Raising only the
upper bound from two to three allows two as a common witness. -/
theorem two_bounds :
    deducible anyNumber [lower] [positive] ∧
    deducible anyNumber [positive, below 2] [small] ∧
    deducible anyNumber [positive, below 3] [small] ∧
    ¬deducible anyNumber [lower, below 2] [small] ∧
    deducible anyNumber [lower, below 3] [small] := by
  have h₂ := second 2 (by decide) (by decide)
  have h₃ := second 3 (by decide) (by decide)
  refine ⟨first, h₂, h₃, ?_, ?_⟩
  · intro d
    obtain ⟨x, _, h⟩ := (cut_iff (extra := [below 2]) first h₂).mp d
    simp [verifies, lower, below] at h
    omega
  · exact (cut_iff (extra := [below 3]) first h₃).mpr
      ⟨2, trivial, by simp [verifies, lower, below]⟩

end Cut
end Philosophy.Logic.Studies.Variation
