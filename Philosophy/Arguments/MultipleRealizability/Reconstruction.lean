module

public import Std

/-!
# Putnam — Multiple realizability

If pain plays the same role in two species, can differences in their nervous systems rule out a
shared physical kind?
-/

@[expose] public section
namespace Philosophy.Arguments.MultipleRealizability

namespace Reconstruction

variable {X K S : Type}

-- Every point is an admissible organism-state. The vocabulary of
-- physical candidate types is an explicit parameter.
def Correlate (p : X → Prop) (allowed : (X → Prop) → Prop) :=
  ∃ f, allowed f ∧ ∀ x, p x ↔ f x

def atoms (label : X → K) (f : X → Prop) :=
  ∃ k, ∀ x, f x ↔ label x = k

def unions (label : X → K) (f : X → Prop) :=
  ∃ accepted : K → Prop, ∀ x, f x ↔ accepted (label x)

def Homogeneous (p : X → Prop) (label : X → K) :=
  ∀ x y, label x = label y → p x → p y

theorem disjunction_iff (p : X → Prop) (label : X → K) :
    Correlate p (unions label) ↔ Homogeneous p label := by
  constructor
  · rintro ⟨f, ⟨accepted, shape⟩, same⟩ x y eq hx
    exact (same y).mpr ((shape y).mpr (eq ▸ (shape x).mp ((same x).mp hx)))
  · intro h
    refine ⟨p, ⟨fun k => ∃ z, label z = k ∧ p z, ?_⟩, fun _ => Iff.rfl⟩
    exact fun x => ⟨fun hx => ⟨x,rfl,hx⟩, fun ⟨z,eq,hz⟩ => h z x eq hz⟩

theorem single_iff {p : X → Prop} (label : X → K) {a : X} (ha : p a) :
    Correlate p (atoms label) ↔
      Homogeneous p label ∧ ∀ x, p x → label x = label a := by
  constructor
  · rintro ⟨f, ⟨k, shape⟩, same⟩
    have eq (x : X) := (same x).trans (shape x)
    exact ⟨fun x y h hx => (eq y).mpr (h.symm.trans ((eq x).mp hx)),
      fun x hx => ((eq x).mp hx).trans ((eq a).mp ha).symm⟩
  · rintro ⟨h,uniq⟩
    exact ⟨p, ⟨label a, fun x => ⟨uniq x, fun e => h a x e.symm ha⟩⟩, fun _ => Iff.rfl⟩

-- The stronger, vocabulary-relative exclusion needed if properties can
-- overlap. Distinct fine labels alone do not supply this premise.
theorem excluded_common_type {p : X → Prop} {allowed : (X → Prop) → Prop}
    {a b : X} (ha : p a) (hb : p b)
    (separates : ∀ f, allowed f → f a → ¬ f b) : ¬ Correlate p allowed := by
  rintro ⟨f, hf, eq⟩
  exact separates f hf ((eq a).mp ha) ((eq b).mp hb)

def Local (p : X → Prop) (structureOf : X → S) (label : X → K) :=
  ∀ s, ∃ k, ∀ x, structureOf x = s → (p x ↔ label x = k)

theorem local_to_union {p : X → Prop} {structureOf : X → S} {label : X → K}
    (h : Local p structureOf label) :
    Correlate p (unions (fun x => (structureOf x, label x))) := by
  apply (disjunction_iff _ _).mpr
  intro x y eq hx
  obtain ⟨k,hk⟩ := h (structureOf x)
  have a : structureOf x = structureOf y := congrArg Prod.fst eq
  have b : label x = label y := congrArg Prod.snd eq
  exact (hk y a.symm).mpr (b.symm.trans ((hk x rfl).mp hx))

-- Deterministic special case of a machine description. A damage cue sets
-- an aversive signal and teaches the machine to avoid a later warning.
-- An overriding goal can block withdrawal even while the signal is on.
inductive Design where
  | mammal | mollusc
  deriving DecidableEq
open Design

structure Input where
  damage : Bool
  warning : Bool
  urgent : Bool

structure Physical where
  design : Design
  wire : Bool
  memory : Bool

structure Role where
  alarm : Bool
  learned : Bool

def functionalStep (r : Role) (i : Input) : Role :=
  ⟨i.damage, i.damage || r.learned⟩

def avoid (r : Role) (i : Input) : Bool :=
  (r.alarm || (r.learned && i.warning)) && !i.urgent

-- Opposite polarities and opposite memory encodings.
def update (x : Physical) (i : Input) : Physical :=
  match x.design with
  | mammal => ⟨mammal, i.damage, i.damage || x.memory⟩
  | mollusc => ⟨mollusc, !i.damage, !i.damage && x.memory⟩

def readRole (x : Physical) : Role :=
  match x.design with
  | mammal => ⟨x.wire, x.memory⟩
  | mollusc => ⟨!x.wire, !x.memory⟩

def withdraw (x : Physical) (i : Input) : Bool :=
  match x.design with
  | mammal => (x.wire || (x.memory && i.warning)) && !i.urgent
  | mollusc => !(x.wire && (x.memory || !i.warning)) && !i.urgent

theorem realizes (x : Physical) (i : Input) :
    readRole (update x i) = functionalStep (readRole x) i ∧
    withdraw x i = avoid (readRole x) i := by
  rcases x with ⟨d,w,m⟩
  rcases i with ⟨u,v,z⟩
  cases d
  · exact ⟨rfl, rfl⟩
  · constructor
    · cases u <;> cases m <;> rfl
    · cases w <;> cases m <;> cases v <;> rfl

def behavior (x : Physical) : List Input → List Bool
  | [] => []
  | i :: rest =>
    let y := update x i
    withdraw y i :: behavior y rest

def prediction (r : Role) : List Input → List Bool
  | [] => []
  | i :: rest =>
    let next := functionalStep r i
    avoid next i :: prediction next rest

theorem whole_history (x : Physical) (inputs : List Input) :
    behavior x inputs = prediction (readRole x) inputs := by
  induction inputs generalizing x with
  | nil => rfl
  | cons i rest ih =>
    simp only [behavior, prediction, (realizes (update x i) i).2, ih, (realizes x i).1]

-- Interpretive bridge. Restrict attention to the two candidate systems,
-- counting the functional alarm as pain for purposes of the test.
def Pain (x : Physical) := (readRole x).alarm = true

def a : Physical := ⟨mammal,true,true⟩
def b : Physical := ⟨mollusc,false,false⟩
def fine (x : Physical) := (x.design,x.wire)

theorem multiple_realization :
    (∀ inputs, behavior a inputs = behavior b inputs) ∧
    Pain a ∧ Pain b ∧ fine a ≠ fine b ∧
    ¬ Correlate Pain (atoms fine) ∧
    Local Pain Physical.design Physical.wire ∧
    Correlate Pain (unions fine) := by
  have localFit : Local Pain Physical.design Physical.wire := by
    intro d
    refine ⟨match d with | mammal => true | mollusc => false, ?_⟩
    rintro ⟨d',w,m⟩ e
    change d' = d at e
    subst d'
    cases d <;> cases w <;> simp [Pain, readRole]
  refine ⟨fun inputs => (whole_history a inputs).trans (whole_history b inputs).symm,
    rfl, rfl, by simp [fine,a,b], ?_, localFit, local_to_union localFit⟩
  intro h
  have eq := ((single_iff fine (p := Pain) (a := a) rfl).mp h).2 b rfl
  simp [fine,a,b] at eq

-- A rival physical vocabulary. The numerical levels are additional
-- calibration assumptions. A single threshold crosses both architectures.
def level (x : Physical) : Nat :=
  match x.design, x.wire with
  | mammal, false => 0
  | mammal, true => 2
  | mollusc, true => 1
  | mollusc, false => 3

def threshold (f : Physical → Prop) :=
  ∃ k : Nat, ∀ x, f x ↔ k ≤ level x

theorem common_magnitude :
    level a ≠ level b ∧ ¬ Correlate Pain (atoms level) ∧
    Correlate Pain threshold ∧ ¬ Correlate Pain (unions Physical.wire) := by
  have ne : level a ≠ level b := by decide
  refine ⟨ne, ?_, ⟨fun x => 2 ≤ level x, ⟨2,fun _ => Iff.rfl⟩, ?_⟩, ?_⟩
  · intro h
    exact ne (((single_iff level (p := Pain) (a := a) rfl).mp h).2 b rfl).symm
  · rintro ⟨d,w,m⟩
    cases d <;> cases w <;> simp [Pain,readRole,level]
  · intro h
    have bad := (disjunction_iff _ _).mp h a ⟨mollusc,true,false⟩ rfl rfl
    cases bad

theorem behavior_dissociates :
    (∃ x i, Pain x ∧ withdraw x i = false) ∧
    (∃ x i, ¬ Pain x ∧ withdraw x i = true) ∧
    behavior ⟨mammal,false,false⟩ [⟨false,true,false⟩,⟨true,false,true⟩,⟨false,true,false⟩] =
      [false,false,true] := by
  exact ⟨⟨a,⟨true,false,true⟩,rfl,rfl⟩,
    ⟨⟨mammal,false,true⟩,⟨false,true,false⟩,by simp [Pain,readRole],rfl⟩,rfl⟩

/-- The observation protocol updates before measuring. Even reachable
    states with different initial alarms can have identical traces for
    every input list. A pre-update probe can distinguish them. -/
theorem erased_alarm :
    ∃ x y : Physical,
      x = update ⟨mammal,false,false⟩ ⟨true,false,false⟩ ∧
      y = update x ⟨false,false,false⟩ ∧
      Pain x ∧ ¬ Pain y ∧
      (∀ inputs, behavior x inputs = behavior y inputs) ∧
      withdraw x ⟨false,false,false⟩ ≠ withdraw y ⟨false,false,false⟩ := by
  refine ⟨⟨mammal,true,true⟩, ⟨mammal,false,true⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro yes
    cases yes
  · intro inputs
    cases inputs <;> rfl
  · exact (by decide : true ≠ false)

end Reconstruction

end Philosophy.Arguments.MultipleRealizability
end
