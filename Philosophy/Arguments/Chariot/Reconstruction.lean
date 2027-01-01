module

public import Std

/-!
# Nāgasena — The chariot and the self

Can a person be real and distinct from the five aggregates while depending on them?
-/

@[expose] public section
namespace Philosophy.Arguments.Chariot

namespace Reconstruction

variable {C B T R : Type}

/-- A public description can license a use of a word exactly when the
use is invariant over realizations of the description. -/

def BasedOn (basis : C → B) (use : C → Prop) :=
  ∃ rule : B → Prop, ∀ c, use c ↔ rule (basis c)

theorem designation_iff (basis : C → B) (use : C → Prop) :
    BasedOn basis use ↔ ∀ c d, basis c = basis d → (use c ↔ use d) := by
  constructor
  · rintro ⟨rule,hr⟩ c d same
    rw [hr c,hr d,same]
  · intro stable
    refine ⟨fun b => ∃ d, basis d = b ∧ use d, fun c => ?_⟩
    exact ⟨fun h => ⟨c,rfl,h⟩, fun ⟨d,e,h⟩ => (stable _ _ e).mp h⟩

/-- The three questions read as tests of a candidate made of some
fixed tokens. The candidate must occur within each inventory, without
being any one token or the entire inventory. -/
def Core (stock : C → T → Prop) (candidate : T → Prop) :=
  (∃ x, candidate x) ∧
  (∀ x, ¬ (∀ y, candidate y ↔ y = x)) ∧
  (∀ c x, candidate x → stock c x) ∧
  (∀ c, ¬ (∀ x, candidate x ↔ stock c x))

/-- Two persistent tokens are enough precisely if each stage has
something else as well. -/
theorem core_iff (stock : C → T → Prop) :
    (∃ s, Core stock s) ↔
      ∃ x y, x ≠ y ∧ ∀ c, stock c x ∧ stock c y ∧
        ∃ z, stock c z ∧ z ≠ x ∧ z ≠ y := by
  constructor
  · rintro ⟨s,⟨x,hx⟩,notSingle,inside,notTotal⟩
    have second : ∃ y, s y ∧ y ≠ x := by
      apply Classical.byContradiction
      intro none
      apply notSingle x
      intro y
      exact ⟨fun hy => Classical.byContradiction (fun ne => none ⟨y,hy,ne⟩),
        fun e => e.symm ▸ hx⟩
    obtain ⟨y,hy,ne⟩ := second
    refine ⟨x,y,ne.symm,fun c => ⟨inside c x hx,inside c y hy,?_⟩⟩
    apply Classical.byContradiction
    intro none
    apply notTotal c
    intro z
    refine ⟨inside c z,fun hz => ?_⟩
    by_cases zx : z = x
    · exact zx.symm ▸ hx
    by_cases zy : z = y
    · exact zy.symm ▸ hy
    exact False.elim (none ⟨z,hz,zx,zy⟩)
  · rintro ⟨x,y,ne,h⟩
    refine ⟨fun z => z = x ∨ z = y,⟨x,Or.inl rfl⟩,?_,?_,?_⟩
    · intro z singleton
      exact ne (((singleton x).mp (Or.inl rfl)).trans ((singleton y).mp (Or.inr rfl)).symm)
    · rintro c z (rfl|rfl)
      · exact (h c).1
      · exact (h c).2.1
    · intro c total
      obtain ⟨z,hz,zx,zy⟩ := (h c).2.2
      exact ((total z).mpr hz).elim zx zy

theorem replaceable (stock : C → T → Prop) (change : ∀ x, ∃ c, ¬ stock c x) :
    ¬ ∃ s, Core stock s := by
  rintro ⟨s,⟨x,hx⟩,_,inside,_⟩
  obtain ⟨c,hc⟩ := change x
  exact hc (inside c x hx)

/-- Role, token and arrangement are deliberately distinct. Every role
can have two different realizations in this small example. -/
inductive Vehicle where | pole | axle | wheels | frame | ropes | yoke | spokes | goad
inductive Aggregate where | form | feeling | perception | formations | consciousness

abbrev Token (R : Type) := R × Bool
structure Situation (R : Type) where
  present : R → Bool
  version : R → Bool
  joined : Bool
  occurred : Bool

def inventory (s : Situation R) (x : Token R) :=
  s.present x.1 = true ∧ s.version x.1 = x.2

def diagram (s : Situation R) := (s.present,s.joined)
def Applies (s : Situation R) := (∀ r, s.present r = true) ∧ s.joined = true
def Report (s : Situation R) := Applies s ∧ s.occurred = true

def scene (v : R → Bool) (joined happened : Bool) : Situation R :=
  ⟨fun _ => true,v,joined,happened⟩

theorem use_on_basis :
    BasedOn (diagram (R := R)) Applies ∧
    BasedOn (fun s : Situation R => (diagram s,s.occurred)) Report := by
  constructor
  · exact ⟨fun d => (∀ r, d.1 r = true) ∧ d.2 = true,fun _ => Iff.rfl⟩
  · exact ⟨fun d => ((∀ r, d.1.1 r = true) ∧ d.1.2 = true) ∧ d.2 = true,
      fun _ => Iff.rfl⟩

theorem inventory_insufficient (v : R → Bool) :
    ¬ BasedOn (inventory (R := R)) Applies ∧ ¬ BasedOn (diagram (R := R)) Report := by
  constructor
  · intro byStock
    have same := (designation_iff _ _).mp byStock (scene v true true) (scene v false true) rfl
    have impossible : false = true := (same.mp ⟨fun _ => rfl,rfl⟩).2
    contradiction
  · intro byDiagram
    have same := (designation_iff _ _).mp byDiagram (scene v true true) (scene v true false) rfl
    have impossible : false = true := (same.mp ⟨⟨fun _ => rfl,rfl⟩,rfl⟩).2
    contradiction

def variants (v : R → Bool) := inventory (scene v true true)

/-- Every version supports both a conventional term and an ordinary
action report. Yet no fixed nonempty selection of tokens survives. -/
theorem replacements (R : Type) :
    (∀ v : R → Bool, Report (scene v true true)) ∧
    ¬ ∃ s, Core (variants (R := R)) s := by
  refine ⟨fun _ => ⟨⟨fun _ => rfl,rfl⟩,rfl⟩,replaceable _ ?_⟩
  intro x
  refine ⟨fun _ => !x.2,fun h => ?_⟩
  have e : (!x.2) = x.2 := h.2
  cases b : x.2 <;> simp [b] at e

/-- Even complete agreement on one inventory leaves proper subgroups
as candidates on this weak interpretation of 'all together'. -/
def snapshot (_ : Unit) : Token Aggregate → Prop := variants (fun _ => false)

theorem subgroup : ∃ s, Core snapshot s := by
  open Aggregate in
    exact (core_iff snapshot).mpr
      ⟨(form,false),(feeling,false),by simp,fun _ =>
       ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(perception,false),⟨rfl,rfl⟩,by simp,by simp⟩⟩

/-- A second test compares a conventional account to one postulating
a real but dependent bearer. Independence is read modally, as the
ability to be present with no components at all. -/
inductive Item (R : Type) where
  | single (x : Token R)
  | whole (stock : Token R → Prop)
  | bearer

def Present (realist : Bool) (s : Situation R) : Item R → Prop
  | .single x => inventory s x
  | .whole p => p = inventory s
  | .bearer => realist = true ∧ Applies s

def Independent (realist : Bool) (b : Item R) :=
  ∃ s, Present realist s b ∧ ∀ x, ¬ inventory s x

def Passes (realist : Bool) (b : Item R) :=
  (∀ x, b ≠ .single x) ∧ (∀ p, b ≠ .whole p) ∧ ¬ Independent realist b

def Extra (R : Type) (realist : Bool) :=
  ∃ b : Item R, Passes realist b ∧ ∀ v : R → Bool, Present realist (scene v true true) b

theorem dependent_iff (r : R) (realist : Bool) : Extra R realist ↔ realist = true := by
  constructor
  · rintro ⟨b,⟨parts,whole,_⟩,here⟩
    cases b with
    | single x => exact False.elim (parts x rfl)
    | whole p => exact False.elim (whole p rfl)
    | bearer => exact (here (fun _ => true)).1
  · intro yes
    refine ⟨.bearer,⟨fun _ h => by contradiction, fun _ h => by contradiction,?_⟩,
      fun _ => ⟨yes,fun _ => rfl,rfl⟩⟩
    rintro ⟨s,h,empty⟩
    exact empty (r,s.version r) ⟨h.2.1 r,rfl⟩

/-- The chariot inference is valid for bearers that require some
one permanent constituent. The witness must be chosen before the case. -/
def AnchorLaw (R : Type) (realist : Bool) :=
  ∀ b : Item R, Passes realist b →
    ∃ x, ∀ s, Present realist s b → inventory s x

theorem no_bearer (realist : Bool) (anchor : AnchorLaw R realist) : ¬ Extra R realist := by
  rintro ⟨b,tests,here⟩
  obtain ⟨x,hx⟩ := anchor b tests
  have bad : (!x.2) = x.2 := (hx _ (here (fun _ => !x.2))).2
  cases e : x.2 <;> simp [e] at bad

theorem anchor_boundary (r : R) (realist : Bool) :
    AnchorLaw R realist ↔ ¬ Extra R realist := by
  refine ⟨no_bearer realist, ?_⟩
  intro none b h
  refine ⟨(r,false),fun s p => ?_⟩
  cases b with
  | single x => exact False.elim (h.1 x rfl)
  | whole q => exact False.elim (h.2.1 q rfl)
  | bearer => exact False.elim (none ((dependent_iff r realist).mpr p.1))

theorem quantifier_gap (r : R) :
    (∀ s : Situation R, Present true s .bearer → ∃ x, inventory s x) ∧
    ¬ ∃ x, ∀ s : Situation R, Present true s .bearer → inventory s x := by
  refine ⟨fun s p => ⟨(r,s.version r),p.2.1 r,rfl⟩,?_⟩
  rintro ⟨x,hx⟩
  have bad : (!x.2) = x.2 :=
    (hx (scene (fun _ => !x.2) true true) ⟨rfl,fun _ => rfl,rfl⟩).2
  cases e : x.2 <;> simp [e] at bad

/-- Read the ordinary report from part facts and arrangement alone. -/
def Observable (realist : Bool) (s : Situation R) :=
  (∀ r, ∃ token, Present realist s (.single (r,token))) ∧
    s.joined = true ∧ s.occurred = true

theorem report_iff (realist : Bool) (s : Situation R) :
    Observable realist s ↔ Report s := by
  constructor
  · rintro ⟨parts,joined,done⟩
    refine ⟨⟨fun r => ?_,joined⟩,done⟩
    obtain ⟨_,h⟩ := parts r
    exact h.1
  · rintro ⟨⟨parts,joined⟩,done⟩
    exact ⟨fun r => ⟨s.version r,parts r,rfl⟩,joined,done⟩

theorem two_readings (r : R) :
    (∀ s : Situation R, Observable false s ↔ Observable true s) ∧
    (∀ v : R → Bool, Observable false (scene v true true)) ∧
    ¬ Extra R false ∧ Extra R true := by
  exact ⟨fun s => (report_iff _ s).trans (report_iff _ s).symm,
    fun v => (report_iff _ _).mpr ((replacements R).1 v),
    fun h => Bool.false_ne_true ((dependent_iff r false).mp h),
    (dependent_iff r true).mpr rfl⟩

theorem chariot_and_monk :
    (∀ v : Vehicle → Bool, Observable false (scene v true true)) ∧
    (∀ v : Aggregate → Bool, Observable false (scene v true true)) ∧
    ¬ Extra Vehicle false ∧ ¬ Extra Aggregate false ∧ Extra Aggregate true :=
  ⟨(two_readings Vehicle.axle).2.1,(two_readings Aggregate.feeling).2.1,
    (two_readings Vehicle.axle).2.2.1,(two_readings Aggregate.feeling).2.2⟩

end Reconstruction

end Philosophy.Arguments.Chariot
end
