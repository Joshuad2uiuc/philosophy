module

public import Philosophy.Arguments.DefiniteDescriptions.Readings
public import Philosophy.Arguments.DefiniteDescriptions.Comparison

/-!
# Russell — Definite descriptions

Retain the coherent exclusion rule and admit an independently grounded restriction on what can
be owned.
-/

@[expose] public section
namespace Philosophy.Arguments.DefiniteDescriptions

namespace Revision
open Comparison

open Approach Scope
structure Inventory where
  count : Nat
  mayOwn : Bool → Bool
def permittedOwner (i : Inventory) (x : Bool) (b : Bool) :=
  !b || (decide (0 < i.count) && i.mayOwn x)
def noFile : Scene := { vacant with believed := true }
def restrict (s : Scene) (i : Inventory) : Scene :=
  {s with retain := fun x b => s.retain x b && permittedOwner i x b}
def unicorn : Inventory := ⟨0,fun _ => true⟩
def horses : Inventory := ⟨7,fun _ => true⟩

theorem register :
    reject available noFile = false ∧ reject inspected noFile = false := by decide

theorem retained :
    reject available (restrict noFile unicorn) = true ∧
    reject available (restrict noFile horses) = false ∧
    reject inspected (restrict noFile unicorn) = false ∧
    reject inspected (restrict noFile horses) = false ∧
    (∀ i, reject available (restrict noFile i) external = true ∧
          reject available (restrict noFile i) predicate = false) :=
  ⟨rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem holdings (i : Inventory) (x b : Bool) :
    permittedOwner i x b = true ↔
      ∃ a : Option Nat, a.isSome = b ∧ ∀ j, a = some j → j < i.count ∧ i.mayOwn x = true := by
  constructor
  · intro h
    cases b
    · exact ⟨none,rfl,by simp⟩
    · simp [permittedOwner] at h
      exact ⟨some 0,rfl,by simpa⟩
  · rintro ⟨(_|j),rfl,h⟩
    · rfl
    · obtain ⟨k,l⟩ := h j rfl
      simp [permittedOwner,l, Nat.zero_lt_of_lt k]

theorem return_case (s : Scene) (k : Scope) (a : Approach) :
    reject a (restrict s horses) k = reject a s k := by
  have h : restrict s horses = s := by
    simp [restrict,permittedOwner,horses]
  rw [h]

def screen (s : Scene) (i : Inventory) (eligible : Profile) : Scene :=
  {s with retain := fun x b => eligible x && (restrict s i).retain x b}

def useLaw (s : Scene) (law : Option Inventory) (ok : Profile) :=
  reject available (screen s (law.getD horses) ok)

theorem boundary (i : Inventory) (ok : Profile) :
    useLaw noFile (some i) ok = true ↔
      (∃ x, ok x = true) ∧ (∀ x, ok x = true → i.count = 0 ∨ i.mayOwn x = false) := by
  change reject available (screen noFile i ok) = true ↔ _
  have h : reject available (screen noFile i ok) = rebuts (screen noFile i ok) := rfl
  rw [h]
  simp [rebuts,coherent,kings,screen,restrict,noFile,vacant,permittedOwner,Bool.exists_bool,Bool.forall_bool]
  grind

def ban : Inventory := { horses with mayOwn := fun _ => false }
def eligible : Profile := fun _ => true

theorem pressure :
    useLaw noFile (some unicorn) eligible = true ∧
    useLaw noFile (some horses) eligible = false ∧
    useLaw noFile none eligible = false ∧
    useLaw noFile (some ban) eligible = true ∧
    useLaw noFile (some ban) (fun _ => false) = false ∧
    useLaw noFile (some { ban with mayOwn := id }) eligible = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem old (s : Scene) :
    useLaw s none eligible = reject available s ∧
    ((useLaw s none eligible = true ∧ reject inspected s = false) ↔
      (¬Reconstruction.unique (applies s.holder)) ∧ s.believed = true ∧
      s.observed = false ∧ rebuts s = true) := by
  have h : screen s horses eligible = restrict s horses := by
    simp [screen,restrict,eligible]
  unfold useLaw
  rw [show (none : Option Inventory).getD horses = horses from rfl,h,return_case]
  exact ⟨rfl,gap_cost s⟩

end Revision

end Philosophy.Arguments.DefiniteDescriptions
end
