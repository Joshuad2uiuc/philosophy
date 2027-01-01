module

public import Philosophy.Arguments.ChineseRoom.Reconstruction

/-!
# Searle — The Chinese Room

When does a realization of the formal procedure establish a counterexample to understanding by
the indicated subject?
-/

@[expose] public section
namespace Philosophy.Arguments.ChineseRoom

namespace Comparison

open Reconstruction

inductive View where
  | material | functional | causal
  deriving DecidableEq
open View

-- Two connected devices and an environmental input mapping.
structure Device where
  input : Bool → Bool
  unit : Bool → Bool
  out : Bool → Bool

def publicReply (d : Device) (x : Bool) := d.out (d.unit (d.input x))
def matchesPublic (d e : Device) := ∀ x, publicReply d x = publicReply e x
def complete (d e : Device) :=
  (∀ x, d.input x = e.input x) ∧ (∀ x, d.unit x = e.unit x) ∧
    ∀ x, d.out x = e.out x

def original : Device := ⟨id,id,id⟩
def altered : Device := ⟨id,(!·),(!·)⟩

theorem interface (d e : Device) (h : complete d e) : matchesPublic d e := by
  intro x
  unfold publicReply
  rw [h.1,h.2.1,h.2.2]

theorem compensation : matchesPublic original altered ∧ ¬ complete original altered := by
  exact ⟨fun x => by cases x <;> rfl,fun h => by have wrong := h.2.1 true; contradiction⟩

structure Copy where
  known : Prop
  bio : Prop
  chip : Device
  power : Prop
  basis : Prop

def valid (r : View) (c : Copy) (understands : Prop) :=
  (understands → c.power) ∧
  (r = material → understands → c.bio) ∧
  (r = functional → c.known → complete original c.chip → understands) ∧
  (c.known → c.basis → understands)

def needs (r : View) (c : Copy) :=
  c.known ∧ (c.basis ∨ (r = functional ∧ complete original c.chip))

theorem boundary (r : View) (c : Copy) :
    (valid r c False ↔ ¬ needs r c) ∧
    (valid r c True ↔ c.power ∧ (r = material → c.bio)) := by
  unfold valid needs
  grind

theorem feasibility (r : View) (c : Copy) :
    (∃ u, valid r c u) ↔ ¬ needs r c ∨ (c.power ∧ (r = material → c.bio)) := by
  constructor
  · rintro ⟨u,h⟩
    by_cases yes : u
    · exact Or.inr ⟨h.1 yes,fun v => h.2.1 v yes⟩
    · left
      rintro ⟨k,b | ⟨f,e⟩⟩
      · exact yes (h.2.2.2 k b)
      · exact yes (h.2.2.1 f k e)
  · rintro (n | p)
    · exact ⟨False,(boundary r c).1.mpr n⟩
    · exact ⟨True,(boundary r c).2.mpr p⟩

-- No known competent original is granted for the script in the room.
def inside : Copy := ⟨False,True,original,True,False⟩
theorem carrier (r : View) (u : Prop) : valid r inside u := by
  simp [valid,inside]

def refute (r : View) (link guest whole : Bool) :=
  ∀ u : Role → Prop, (∀ x, valid r inside (u x)) →
    (link = true → u .process → u .speaker) → ¬ u .speaker →
    ¬ (Runs .memorized → u .speaker ∨ (whole = true ∧ u .process) ∨ (guest = true ∧ u .guest))

theorem room (r : View) (link guest whole : Bool) :
    refute r link guest whole ↔ guest = false ∧ (whole = false ∨ link = true) := by
  have mem := both_run .memorized
  constructor
  · intro h
    have guestTest := h (fun x => x = .guest) (fun _ => carrier r _) (by simp) (by simp)
    have outside : guest = false := by simp [mem] at guestTest; exact guestTest
    refine ⟨outside,?_⟩
    by_cases l : link = true
    · exact Or.inr l
    · have processTest := h understandsSystems (fun _ => carrier r _) (fun a => False.elim (l a))
        (systems_reply true).2.1
      simp [understandsSystems,mem] at processTest
      exact Or.inl processTest
  · rintro ⟨g,k⟩ u _ tr no someRole
    have present := someRole mem
    grind

theorem denials (r : View) :
    refute r false false false ∧ ¬ refute r false false true ∧
    refute r true false true ∧ ¬ refute r true true true ∧
    ∃ u : Role → Prop, (∀ x, valid r inside (u x)) ∧ ¬ u .speaker := by
  refine ⟨(room ..).mpr (by decide),?_,(room ..).mpr (by decide),?_,
    ⟨fun _ => False,fun _ => carrier _ _,id⟩⟩ <;> simp [room]

def made (d : Device) (power basis : Prop) : Copy := ⟨True,False,d,power,basis⟩

theorem missing (r : View) :
    (∀ (cs : Role → Copy) (u : Role → Prop), (∀ x, valid r (cs x) (u x)) →
      (∀ x, ¬ (cs x).power) → ¬ ∃ x, u x) ∧
    valid r (made altered False False) False := by
  constructor
  · rintro cs u all no ⟨x,hx⟩
    exact no x ((all x).1 hx)
  · apply (boundary _ _).1.mpr
    exact fun h => h.2.elim id (fun v => compensation.2 v.2)

theorem silicon (r : View) :
    (∀ (c : Copy) (u : Prop), ¬ c.bio → valid r c u → ¬ u) ↔ r = material := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro h
    exact all (made altered True False) True id
      ((boundary _ _).2.mpr ⟨True.intro,h⟩) True.intro
  · exact fun h _ _ no supported u => no (supported.2.1 h u)

theorem transcript (r : View) :
    ∃ c, c.known ∧ ¬ c.bio ∧ matchesPublic original c.chip ∧ valid r c False :=
  ⟨made altered False False,True.intro,id,compensation.1,(missing r).2⟩

theorem units (r : View) :
    (∃ c, c.known ∧ ¬ c.bio ∧ complete original c.chip ∧ valid r c False) ↔
      r ≠ functional := by
  constructor
  · rintro ⟨_,k,_,e,v⟩ f
    exact v.2.2.1 f k e
  · intro nf
    exact ⟨made original True False,True.intro,id,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
      (boundary _ _).1.mpr (fun h => h.2.elim id (fun p => nf p.1))⟩

theorem basis (r : View) :
    (∀ (c : Copy) (u : Prop), valid r c u → c.known → c.basis → u) ∧
    ((∃ c u, c.known ∧ ¬ c.bio ∧ complete original c.chip ∧ c.basis ∧ valid r c u) ↔
      r ≠ material) := by
  refine ⟨fun _ _ v => v.2.2.2,?_⟩
  constructor
  · rintro ⟨_,_,k,no,_,s,v⟩ m
    exact no (v.2.1 m (v.2.2.2 k s))
  · intro h
    exact ⟨made original True True,True,True.intro,id,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
      True.intro,(boundary _ _).2.mpr ⟨True.intro,h⟩⟩

theorem power_alone :
    ∀ u, valid causal (made original True False) u := by
  simp [valid,made]

-- Repeated complete replacements with the same fixed wiring.
theorem series (dev : Nat → Device) (start : dev 0 = original)
    (step : ∀ n, complete (dev n) (dev (n+1)))
    (c : Nat → Copy) (hardware : ∀ n, (c n).chip = dev n)
    (understands : Nat → Prop) (initial : understands 0)
    (fromLast : ∀ n, understands n → (c (n+1)).known)
    (copies : ∀ n, valid functional (c n) (understands n)) (n : Nat) :
    complete original (dev n) ∧ understands n := by
  induction n with
  | zero => rw [start]; exact ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,initial⟩
  | succ n ih =>
    have next : complete original (dev (n+1)) :=
      ⟨fun i => (ih.1.1 i).trans ((step n).1 i),
       fun i => (ih.1.2.1 i).trans ((step n).2.1 i),
       fun i => (ih.1.2.2 i).trans ((step n).2.2 i)⟩
    exact ⟨next,(copies _).2.2.1 rfl (fromLast n ih.2) (by rw [hardware]; exact next)⟩

-- The device determines which answer slip a query about a stored story returns.
def implemented (d : Device) : Machine (Option Bool) :=
  { script with reply := fun memory card => script.reply (memory.map (publicReply d)) card }

theorem script_open (r : View) :
    Implements (implemented altered) script id ∧ valid r (made altered False False) False ∧
    (r ≠ material → valid r (made altered True False) True) := by
  refine ⟨?_,(missing r).2,fun nf => (boundary _ _).2.mpr ⟨True.intro,nf⟩⟩
  refine ⟨rfl,fun _ _ => rfl,?_⟩
  rintro (_ | b) card
  · rfl
  · have eq : publicReply altered b = b := (compensation.1 b).symm
    change script.reply (some (publicReply altered b)) card = _
    rw [eq]
    rfl

end Comparison

end Philosophy.Arguments.ChineseRoom
end
