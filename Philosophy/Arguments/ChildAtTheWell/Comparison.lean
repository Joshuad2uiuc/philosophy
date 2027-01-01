module

public import Philosophy.Arguments.ChildAtTheWell.Reconstruction

/-!
# Mencius — The child at the well

Does the first response manifest a compassionate beginning, and what does that license about
intervention?
-/

@[expose] public section
namespace Philosophy.Arguments.ChildAtTheWell

namespace Comparison

open Reconstruction

-- A source can contribute to the impulse even with another sufficient cause.
structure Encounter where
  noticed : Bool
  forOther : Bool
  responsive : Bool
  duty : Bool
  praise : Bool
  able : Bool
  did : Bool

def feels (s : Encounter) := s.noticed && s.forOther
def urge (s : Encounter) :=
  s.noticed && ((s.forOther && s.responsive) || s.duty || s.praise)

def concern (s : Encounter) := feels s = true
def together (s : Encounter) := concern s ∧ urge s = true
abbrev Reading := Encounter → Prop

def bang : Encounter := ⟨false,false,false,false,false,true,false⟩
def care : Encounter := ⟨true,true,true,false,false,true,true⟩
def blocked : Encounter := {care with able := false, did := false}
def pity : Encounter := {care with responsive := false, did := false}
def rule : Encounter := {pity with duty := true, did := true}
def audience : Encounter := {care with forOther := false, praise := true}

theorem affect :
    ¬ concern bang ∧ concern care ∧ concern blocked ∧
    concern pity ∧ concern rule ∧ ¬ concern audience := by
  unfold concern
  decide

theorem paired :
    ¬ together bang ∧ together care ∧ together blocked ∧
    ¬ together pity ∧ together rule ∧ ¬ together audience := by
  unfold together concern
  decide

def stripped (s : Encounter) : Encounter := {s with duty := false, praise := false}
def active (s : Encounter) := concern s ∧ urge (stripped s) = true

theorem channels (s : Encounter) :
    active s ↔ concern s ∧ s.responsive = true := by
  simp [active,stripped,concern,feels,urge]
  grind

theorem remainder (s : Encounter) :
    together s ∧ ¬ active s ↔
    concern s ∧ s.responsive = false ∧ (s.duty = true ∨ s.praise = true) := by
  rw [channels]
  simp [together,concern,feels,urge]
  grind

theorem revised :
    ¬ active bang ∧ active care ∧ active blocked ∧
    ¬ active pity ∧ ¬ active rule ∧ ¬ active audience := by
  simp only [channels]
  unfold concern
  decide

def observable (s : Encounter) := (feels s,urge s,s.able,s.did)

theorem controls :
    observable rule = observable care ∧ active care ∧ ¬ active rule ∧
    active {care with duty := true} ∧
    urge {care with duty := true, forOther := false} = true := by
  simp only [channels]
  unfold concern
  decide

-- A diagnosis of the first episode can be true even when the later deed is missing.
inductive Method where
  | hand | policy | rope
  deriving DecidableEq
open Method

structure Emergency where
  urgent : Prop
  workable : Method → Prop
  barred : Method → Prop

def permitted (e : Emergency) (act : Option Method) : Prop := by
  classical
  exact if e.urgent ∧ (∃ k, e.workable k) then
    ∃ k, act = some k ∧ e.workable k
  else ∀ k, act = some k → ¬ e.barred k

def Required (e : Emergency) (m : Method) :=
  permitted e (some m) ∧ ∀ act, permitted e act → act = some m

theorem rescue (e : Emergency) (m : Method) :
    Required e m ↔ e.urgent ∧ e.workable m ∧ ∀ k, e.workable k → k = m := by
  unfold Required permitted
  by_cases h : e.urgent ∧ ∃ k, e.workable k
  · simp only [h]
    constructor
    · rintro ⟨⟨k,hk,a⟩,all⟩
      cases hk
      exact ⟨True.intro,a,fun i hi => Option.some.inj (all (some i) ⟨i,rfl,hi⟩)⟩
    · rintro ⟨_,a,uniq⟩
      refine ⟨⟨m,rfl,a⟩,?_⟩
      rintro _ ⟨k,rfl,hk⟩
      rw [uniq k hk]
  · constructor
    · rintro ⟨_,all⟩
      have bad := all none (by simp [h])
      contradiction
    · exact fun a => False.elim (h ⟨a.1,m,a.2.1⟩)

def water : Emergency := ⟨True,fun k => k = hand,fun k => k = hand⟩
def state : Emergency := ⟨True,fun k => k = policy,fun k => k = hand⟩
def ordinary : Emergency := {water with urgent := False}

def full (act : Bool) : Encounter := {care with did := act}

theorem common :
    (∀ a, concern (full a)) ∧ (∀ a, together (full a)) ∧ ∀ a, active (full a) :=
  ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

theorem emergency (R : Reading) (h : ∀ a, R (full a)) :
    (∃ s, R s ∧ s.able = true ∧ water.barred hand ∧ Required water hand) ∧
    (∃ s, R s ∧ s.able = true ∧ Required water hand ∧ s.did = false) ∧
    (∃ s, R s ∧ Required state policy ∧ ¬ Required state hand) := by
  simp only [rescue]
  have waterRule : water.urgent ∧ water.workable hand ∧ ∀ k, water.workable k → k = hand := ⟨True.intro,rfl,fun _ hk => hk⟩
  exact ⟨⟨full true,h _,rfl,rfl,waterRule⟩,
    ⟨full false,h _,rfl,waterRule,rfl⟩,
    ⟨full false,h _,⟨True.intro,rfl,fun _ hk => hk⟩,fun k => by cases k.2.1⟩⟩

theorem limit :
    active care ∧ ¬ Required ordinary hand ∧
    ¬ Required {water with workable := fun k => k = hand ∨ k = rope} hand ∧
    Required water hand ∧ ¬ active rule := by
  simp only [rescue]
  refine ⟨revised.2.1,fun h => h.1,?_,⟨True.intro,rfl,fun _ hk => hk⟩,revised.2.2.2.2.1⟩
  intro h
  have bad := h.2.2 rope (Or.inr rfl)
  contradiction

def complies (e : Emergency) (usedHand : Bool) :=
  permitted e (if usedHand then some hand else none)

theorem execution (a : Bool) :
    ¬ permitted ordinary (some hand) ∧
    (complies water a ↔ a = true) ∧ Required water hand ∧
    Required state policy ∧ ¬ Required state hand := by
  have req : Required water hand := (rescue _ _).mpr ⟨True.intro,rfl,fun _ hk => hk⟩
  have aid : Required state policy := (rescue _ _).mpr ⟨True.intro,rfl,fun _ hk => hk⟩
  refine ⟨?_,?_,req,aid,fun h => by cases (rescue _ _).mp h |>.2.1⟩
  · simp [permitted,ordinary,water]
  · exact ⟨fun h => by cases a <;> simp_all [complies,permitted,water],fun h => h.symm ▸ req.1⟩

end Comparison

end Philosophy.Arguments.ChildAtTheWell
end
