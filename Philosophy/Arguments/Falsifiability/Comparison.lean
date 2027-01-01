module

public import Philosophy.Arguments.Falsifiability.Reconstruction

/-!
# Popper — Falsifiability

Is there a basis here for counting the tested theory as falsified in scientific practice?
-/

@[expose] public section
namespace Philosophy.Arguments.Falsifiability

namespace Comparison
open Reconstruction

variable {X : Type}
abbrev Predictions (X : Type) := X → Option Nat

structure RecordOf (X : Type) where
  old : Predictions X
  primary : Predictions X
  alternatives : List (Predictions X)
  supported : X → Bool
  surprising : X → Bool
  entries : List X
  rivals : List (Predictions X)
  tolerance : X → Nat := fun _ => 0

def admissible (s : RecordOf X) := s.primary :: s.alternatives

def fits (t : Nat) (x y : Nat) := decide (x ≤ y + t ∧ y ≤ x + t)
def fails (s : RecordOf X) (d : Predictions X) (x : X) :=
  match s.old x, d x with
  | some p,some y => !(fits (s.tolerance x) p y)
  | _,_ => false

def conflict (s : RecordOf X) (d : Predictions X) :=
  s.entries.any (fails s d)
def excludes (s : RecordOf X) := (admissible s).all (conflict s)
def effect (s : RecordOf X) :=
  (admissible s).all (fun d => s.entries.any (fun x => s.supported x && fails s d x))

def retains (s : RecordOf X) (r : Predictions X) :=
  s.entries.all fun x =>
    match s.old x with
    | none => true
    | some y =>
        (admissible s).all (fun d => fails s d x) ||
          (r x).any (fits (s.tolerance x) y)

def corroborated (s : RecordOf X) (r : Predictions X) :=
  s.entries.any fun x =>
    (s.old x).isNone && s.surprising x && s.supported x &&
    (r x).any (fun y =>
      (admissible s).all (fun d => (d x).any (fits (s.tolerance x) y)))

def improves (s : RecordOf X) :=
  s.rivals.any fun r => retains s r && corroborated s r

theorem force (s : RecordOf X) (d : Predictions X) :
    conflict s d = true ↔
      Forces s.entries (fun x => !(fails s d x)) (fun w => ¬ Law w) := by
  rw [refutation_iff]
  simp [conflict]

theorem escape (s : RecordOf X) :
    excludes s = false ↔
      ∃ d ∈ admissible s, ∃ w : World X, Fits s.entries (fun x => !(fails s d x)) w ∧ Law w := by
  have hf (d : Predictions X) :
      conflict s d = false ↔ ∃ w : World X, Fits s.entries (fun x => !(fails s d x)) w ∧ Law w := by
    rw [← Bool.not_eq_true,force]
    simp [Forces]
  simp [excludes,hf]

theorem sound (s : RecordOf X) : effect s = true → excludes s = true := by
  simp only [effect,excludes,conflict,List.all_eq_true,List.any_eq_true,Bool.and_eq_true]
  intro h d hd
  obtain ⟨x,hx,_,f⟩ := h d hd
  exact ⟨x,hx,f⟩

theorem split (s : RecordOf X) :
    improves s = false ↔ ∀ r ∈ s.rivals, corroborated s r = true → retains s r = false := by
  simp [improves]
  grind

inductive Site where | specimen | earlier | extension deriving DecidableEq
open Site

def table (a b c : Option Nat) : Predictions Site
  | specimen => a
  | earlier => b
  | extension => c

def old := table (some 1) (some 5) none
def failed := table (some 0) (some 5) none
def advanced := table (some 0) (some 5) (some 2)
def loses := table (some 0) (some 8) (some 2)
def test (d : Predictions Site) (rivals : List (Predictions Site)) : RecordOf Site :=
  {old, primary := d, alternatives := [], supported := fun _ => true,
    surprising := fun x => x == extension, entries := [specimen,earlier,extension], rivals}

def corroboration := test failed []
def once := {corroboration with supported := fun x => x != specimen}
def disturbed := {corroboration with alternatives := [old]}
def stronger := test advanced [advanced]
def exceptionOnly := test failed [failed]
def waiting := test failed [advanced]
def forgetful := test advanced [loses]
def compatible := test (table (some 1) (some 5) (some 2)) [table (some 1) (some 5) (some 2)]
def family : RecordOf Nat :=
  {old := fun _ => some 1, primary := fun x => if x < 2 then some 0 else none,
    alternatives := [], supported := fun x => decide (x < 2),
    surprising := fun _ => false, entries := [0,1], rivals := []}

theorem laboratory :
    (excludes once = true ∧ effect once = false ∧ improves once = false) ∧
    (excludes corroboration = true ∧ effect corroboration = true ∧ improves corroboration = false) ∧
    (excludes disturbed = false ∧ effect disturbed = false ∧ improves disturbed = false) ∧
    conflict disturbed disturbed.primary = true ∧
    conflict disturbed old = false := by decide

theorem limited :
    excludes family = true ∧ effect family = true ∧ improves family = false ∧
    ∃ x, x ∉ family.entries ∧ family.primary x = none :=
  ⟨rfl,rfl,rfl,2,by decide,rfl⟩

theorem competitors :
    (excludes stronger = true ∧ effect stronger = true ∧ improves stronger = true) ∧
    (excludes exceptionOnly = true ∧ effect exceptionOnly = true ∧ improves exceptionOnly = false) ∧
    (excludes waiting = true ∧ effect waiting = true ∧ improves waiting = false) ∧
    (excludes forgetful = true ∧ effect forgetful = true ∧ improves forgetful = false) ∧
    (excludes compatible = false ∧ effect compatible = false ∧ improves compatible = true) :=
  by decide

theorem one_theory :
    let joint := {stronger with rivals := [failed,loses]}
    retains joint failed = true ∧ corroborated joint loses = true ∧
    retains joint loses = false ∧ corroborated joint failed = false ∧
    improves joint = false := by decide

-- Prediction dates may vary from rival to rival and from site to site.
structure Dates (X : Type) where
  announced : Predictions X → X → Nat
  tested : X → Nat

def overturned (s : RecordOf X) (strict : Bool) (x : X) :=
  (!strict || s.supported x) && (admissible s).all (fun d => fails s d x)

def keeps (s : RecordOf X) (strict : Bool) (r : Predictions X) :=
  s.entries.all fun x =>
    match s.old x with
    | none => true
    | some y => overturned s strict x || (r x).any (fits (s.tolerance x) y)

def extra (s : RecordOf X) (time : Dates X) (r : Predictions X) :=
  s.entries.any fun x =>
    decide (time.announced r x < time.tested x) && s.supported x &&
    ((s.surprising x && (s.old x).isNone) ||
      (overturned s true x && fails s r x)) &&
    (r x).any (fun y =>
      (admissible s).all (fun d => (d x).any (fits (s.tolerance x) y)))

def progressive (s : RecordOf X) (time : Dates X) (strict : Bool) :=
  s.rivals.any fun r => keeps s strict r && extra s time r

def early (X : Type) : Dates X := ⟨fun _ _ => 0,fun _ => 1⟩
def routine : Dates Site := ⟨fun _ x => if x = specimen then 2 else 0,fun _ => 1⟩

theorem bare (s : RecordOf X) (r : Predictions X) :
    keeps s false r = retains s r := by simp [keeps,overturned,retains]

theorem support_cost (s : RecordOf X) (r : Predictions X) :
    keeps s true r = true → keeps s false r = true := by
  simp only [keeps,List.all_eq_true]
  intro h x hx
  specialize h x hx
  cases e : s.old x <;> simp [e,overturned] at * <;> grind

theorem chronology :
    improves exceptionOnly = false ∧
    progressive exceptionOnly (early Site) true = true ∧
    progressive exceptionOnly routine true = false ∧
    effect exceptionOnly = true := by decide

def fragile := {stronger with supported := fun x => x != specimen}
def inherits := {stronger with rivals := [table (some 1) (some 5) (some 2)]}
theorem costs :
    (progressive fragile routine false = true ∧ progressive fragile routine true = false ∧
      effect fragile = false) ∧
    (progressive inherits routine true = true ∧ effect inherits = true ∧
      ∀ r ∈ inherits.rivals, r specimen = some 1 ∧ inherits.primary specimen = some 0) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  simp [inherits,stronger,test,advanced,table]

theorem renewed :
    progressive once routine true = false ∧ progressive corroboration routine true = false ∧
    progressive disturbed routine true = false ∧ progressive family (early Nat) true = false ∧
    progressive stronger routine true = true ∧ progressive exceptionOnly routine true = false ∧
    progressive waiting routine true = false ∧ progressive forgetful routine true = false ∧
    progressive compatible routine true = true := by decide

def defects := {stronger with primary := table (some 0) (some 3) (some 2)}
theorem second_failure :
    progressive defects routine true = true ∧
    effect defects = true ∧ fails defects defects.primary specimen = true ∧
    fails defects defects.primary earlier = true ∧
    advanced specimen = defects.primary specimen ∧ advanced earlier = defects.old earlier ∧
    advanced earlier ≠ defects.primary earlier := by decide

end Comparison

end Philosophy.Arguments.Falsifiability
end
