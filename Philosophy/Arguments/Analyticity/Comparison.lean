module

public import Philosophy.Arguments.Analyticity.Reconstruction

/-!
# Quine — The attack on analyticity

When can a pupil treat a denial as turning on the use of words, and how far does that lesson
reach?
-/

@[expose] public section
namespace Philosophy.Arguments.Analyticity

namespace Comparison
open Reconstruction

structure Use where
  lesson : Bool
  accepts : Bool → Bool → Prop -- literal?, demonstration supplied?
  refuses : ¬accepts true false

def report (taught canShow : Bool) : Use where
  lesson := taught
  accepts literal shown := shown = true ∧ (literal = false ∨ canShow = true)
  refuses := fun h => Bool.noConfusion h.1
def confirms (u : Use) (literal shown : Bool) := literal = true ∧ u.accepts literal shown
def current (u : Use) := ¬ ∃ l s, confirms u l s
def learned (u : Use) := u.lesson = true
def corroborated (u : Use) := current u ∧ learned u
def teaches (r : Use → Prop) (u v : Use) := ¬r u ∧ r v

theorem independent (l d : Bool) :
    (learned (report l d) ↔ l = true) ∧ (current (report l d) ↔ d = false) ∧
    (corroborated (report l d) ↔ l = true ∧ d = false) := by
  cases l <;> cases d <;> simp [corroborated,learned,current,confirms,report]

theorem literal (u : Use) :
    ¬confirms u false true ∧ (current u ↔ ¬u.accepts true true) := by
  have h := u.refuses
  simp [current,confirms,h]

theorem shared (r : Use → Prop) (h : r = current ∨ r = learned ∨ r = corroborated) :
    teaches r (report false true) (report true false) ∧
    (∃ u v : Use, (u.accepts true false ↔ v.accepts true false) ∧ ¬(r u ∧ r v)) ∧
    (report true false).accepts false true ∧ ¬confirms (report true false) false true := by
  have t : teaches r (report false true) (report true false) := by
    rcases h with rfl | rfl | rfl <;> simp [teaches,current,learned,corroborated,report,confirms]
  exact ⟨t,⟨report false true,report true false,iff_of_false (Use.refuses _) (Use.refuses _),
    fun k => t.1 k.1⟩,⟨rfl,.inl rfl⟩,(literal _).1⟩

theorem change :
    current (report false false) ∧ ¬learned (report false false) ∧
    learned (report true true) ∧ ¬ current (report true true) ∧
    ¬corroborated (report false false) ∧ ¬corroborated (report true true) := by
  simp [corroborated,learned,current,confirms,report]

def ravens (v : Reading Bool Bool) := ∀ x, v false x → v true x
def classes : Reading Bool Bool := fun r x => r = true ∨ x = false

theorem design :
    (∀ v, ravens v → ¬∃ x, v false x ∧ ¬v true x) ∧
    ravens classes ∧ classes false false ∧ ¬AnalyticEq ravens false true := by
  exact ⟨fun _ h ⟨_,k,n⟩ => n (h _ k),fun _ _ => .inl rfl,.inr rfl,
    fun k => ((k classes (fun _ _ => .inl rfl) true).mpr (.inl rfl)).elim
      (fun x => Bool.noConfusion x) (fun x => Bool.noConfusion x)⟩

def actual : Reading Bool Unit := fun _ _ => True
def license (loose : Bool) : RangeOf Bool Unit :=
  fun u => loose = true ∨ Agree u false true

theorem lexical (d : Bool) :
    license d actual ∧ Substitute (license d) actual Plain false true ∧
    (Substitute (license d) actual (fun _ => True) false true ↔ d = false) := by
  have h : Agree actual false true := fun _ => Iff.rfl
  have a : license d actual := .inr h
  refine ⟨a,(extensional ..).mpr h,?_⟩
  rw [rich a]
  cases d
  · exact iff_of_true (fun _ k => k.resolve_left (by decide)) rfl
  exact iff_of_false (fun k =>
    Bool.noConfusion (show true = false from (k (fun v _ => v = false)
      (.inl rfl) ()).mp rfl)) (by decide)

inductive Topic where | skill | age | further deriving DecidableEq
open Topic
def course (d : Bool) : Topic → Use
  | skill => report false true
  | age => report true false
  | further => report (!d) d

def determines (r : Use → Prop) (seen : Topic → Prop) :=
  ∀ d e, (∀ x, seen x → (r (course d x) ↔ r (course e x))) →
    ∀ x, r (course d x) ↔ r (course e x)

theorem depth (r : Use → Prop) (h : r = current ∨ r = learned ∨ r = corroborated)
    (seen : Topic → Prop) :
    determines r seen ↔ seen further := by
  have t := (shared r h).1
  constructor
  · intro f
    apply Classical.byContradiction
    intro n
    have a : ∀ x, seen x → (r (course false x) ↔ r (course true x)) := by
      intro x k
      cases x with
      | skill | age => exact Iff.rfl
      | further => exact (n k).elim
    exact t.1 ((f false true a further).mp t.2)
  intro k d e v x
  cases x with
  | skill | age => exact Iff.rfl
  | further => exact v further k

theorem open_lesson (r : Use → Prop) (h : r = current ∨ r = learned ∨ r = corroborated) :
    ¬ determines r (· ≠ further) ∧
    ∀ d, (r (course d further) ↔ Substitute (license d) actual (fun _ => True) false true) := by
  refine ⟨by simp [depth r h],?_⟩
  intro d
  rw [(lexical d).2.2]
  cases d
  · exact iff_of_true (shared r h).1.2 rfl
  exact iff_of_false (shared r h).1.1 (by decide)

-- Each learned step extracts one conjunct. A direct lesson is a leaf.
inductive Formula where
  | claim (x : Bool)
  | both (p q : Formula)
open Formula
inductive Derive (taught : Formula → Prop) (proj : Bool) : Formula → Prop
  | given {p} : taught p → Derive taught proj p
  | left {p q} : proj = true → Derive taught proj (both p q) → Derive taught proj p
  | right {p q} : proj = true → Derive taught proj (both p q) → Derive taught proj q

def lessonPlan (joined : Bool) (p : Formula) :=
  p = if joined then both (claim true) (claim false) else claim false

theorem closure_test (j k : Bool) :
    Derive (lessonPlan j) k (claim true) ↔ j = true ∧ k = true := by
  constructor
  · intro h
    have src {p} (t : Derive (lessonPlan j) k p) :
        lessonPlan j p ∨ (j = true ∧ k = true) := by
      induction t with
      | given a => exact .inl a
      | left a _ ih | right a _ ih =>
        apply Or.inr
        rcases ih with b|b
        · cases j <;> simp_all [lessonPlan]
        exact b
    exact (src h).resolve_left (by cases j <;> simp [lessonPlan])
  rintro ⟨rfl,rfl⟩
  exact .left (q := claim false) rfl (.given rfl)

-- Actual assent also needs willingness to follow the evidence.
def observe (u : Use) (receptive : Bool) (l s : Bool) :=
  u.accepts l s ∧ receptive = true
theorem prejudice (u : Use) (w : Bool) :
    (¬ observe u w true true ↔ current u ∨ w = false) ∧
    (∀ v l s, observe u false l s ↔ observe v false l s) := by
  rw [(literal u).2]
  cases w <;> simp [observe]

theorem conservative (u : Use) :
    (current u ∧ ¬corroborated u ↔ current u ∧ ¬ learned u) ∧
    (learned u ∧ ¬corroborated u ↔ learned u ∧ ¬current u) := by
  simp [corroborated] <;> grind
end Comparison

end Philosophy.Arguments.Analyticity
end
