module

public import Philosophy.Arguments.Mover.Readings
public import Philosophy.Arguments.Mover.Comparison

/-!
# Nāgārjuna — The mover moves

Count a second role only when each admissible pair of witnesses is distinct.
-/

@[expose] public section
namespace Philosophy.Arguments.Mover

namespace Revision

open Comparison
open Comparison.Count

abbrev Flame := Bool → Exercise → Prop
def covers (a : Flame) := ∀ b, ∃ e, a b e
def apartFuel (a : Flame) := ∀ e, a false e → ¬a true e
def inPlace (a : Flame) := ∀ e f, a false e → a true f → e.frame = f.frame
def need (c : Count) (a : Flame) :=
  ∀ e f, a false e → a true f → assigned c e f = true

theorem powers_iff (e f : Exercise) : assigned powers e f = true ↔ e ≠ f := by
  simp [assigned,requiresPair,possible]
  grind

theorem people_iff (e f : Exercise) :
    assigned restricted e f = true ↔ e.frame = f.frame ∧ e ≠ f := by
  rw [← one_mover ⟨e,f,false⟩]
  simp [assigned,requiresPair]

theorem minimum (a : Flame) : need powers a ↔ apartFuel a := by
  constructor
  · exact fun h e l r => (powers_iff e e).mp (h e e l r) rfl
  · exact fun h e f l r => (powers_iff e f).mpr (fun eq => h e l (eq.symm ▸ r))

theorem transfer_back (a : Flame) (site : inPlace a) :
    need restricted a ↔ need powers a := by
  exact ⟨fun h e f l r => (powers_iff _ _).mpr ((people_iff _ _).mp (h e f l r)).2,
    fun h e f l r => (people_iff _ _).mpr ⟨site _ _ l r,(powers_iff _ _).mp (h e f l r)⟩⟩

def label (e f : Exercise) : Flame := fun b x => x = if b then f else e
theorem original (c : Count) (e f : Exercise) :
    covers (label e f) ∧ (need c (label e f) ↔ assigned c e f = true) := by
  simp [covers,label,need]

def parcel (x : Bool) : Exercise := {serial := if x then 1 else 0}
def splitFire := label (parcel false) (parcel true)
def joint := label (parcel false) (parcel false)

theorem separate (a : Flame) (h : apartFuel a) (s : inPlace a) :
    need powers a ∧ need restricted a ∧
    covers splitFire ∧ apartFuel splitFire ∧ inPlace splitFire := by
  have q := (minimum a).mpr h
  refine ⟨q,(transfer_back a s).mpr q,(original powers _ _).1,?_,?_⟩
  · simp [apartFuel,splitFire,label,parcel]
  · simp [inPlace,splitFire,label,parcel]

theorem together :
    covers joint ∧ inPlace joint ∧ ¬need powers joint ∧ ¬need restricted joint := by
  refine ⟨(original powers _ _).1,?_,fun h =>
    (minimum _).mp h _ rfl rfl,fun h => (people_iff _ _).mp (h _ _ rfl rfl) |>.2 rfl⟩
  simp [inPlace,joint,label]

def possibleTwo (a : Flame) :=
  ∃ e f, a false e ∧ a true f ∧ assigned powers e f = true

theorem possibility (a : Flame) (h : covers a) (p : apartFuel a) :
    possibleTwo a := by
  obtain ⟨e,l⟩ := h false
  obtain ⟨f,r⟩ := h true
  exact ⟨e,f,l,r,(minimum _).mpr p _ _ l r⟩

def mixed : Flame := fun b x => x = {serial := 2} ∨ splitFire b x
theorem ambiguity :
    covers mixed ∧ inPlace mixed ∧ possibleTwo mixed ∧ ¬need powers mixed ∧
    ¬possibleTwo joint := by
  refine ⟨?_,?_,⟨parcel false,parcel true,Or.inr rfl,Or.inr rfl,by decide⟩,
    fun h => (minimum _).mp h {serial := 2} (Or.inl rfl) (Or.inl rfl),?_⟩
  · intro b
    exact ⟨{serial := 2},Or.inl rfl⟩
  · simp [inPlace,mixed,splitFire,label,parcel]
    grind
  · simp [possibleTwo,joint,label,powers_iff]

def byParcel (x y : Nat) := assigned powers {serial := x} {serial := y}
theorem overshoot (x y : Nat) (h : x ≠ y) :
    byParcel x y = true ∧ ¬ need powers joint := by
  exact ⟨(powers_iff _ _).mpr (fun e => h (congrArg Exercise.serial e)),together.2.2.1⟩

theorem unequal : need powers (label apart.first apart.other) ∧
    ¬ need restricted (label apart.first apart.other) := by
  rw [(original _ _ _).2,(original _ _ _).2]
  decide

end Revision

end Philosophy.Arguments.Mover
end
