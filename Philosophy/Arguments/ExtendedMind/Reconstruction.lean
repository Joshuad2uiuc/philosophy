module

public import Std

/-!
# Clark and Chalmers — The extended mind

Does Otto already believe the museum is on 53rd Street if his notebook guides him like Inga’s
memory but responds differently to correction?
-/

@[expose] public section
namespace Philosophy.Arguments.ExtendedMind

namespace Reconstruction

/- For one question with mutually exclusive answers P, fix ordinary
memory cases as anchors. Generate the least attribution respecting
parity. Other attributions may allow additional cases. -/
variable {X P R : Type}

def Anchored (standard : P → X) (believes : X → P → Prop) :=
  ∀ p q, believes (standard p) q ↔ p = q

def Parity (profile : X → R) (believes : X → P → Prop) :=
  ∀ x y, profile x = profile y → ∀ p, believes x p ↔ believes y p

def Least (standard : P → X) (profile : X → R) (x : X) (p : P) :=
  profile x = profile (standard p)

def Separates (standard : P → X) (profile : X → R) :=
  ∀ p q, profile (standard p) = profile (standard q) → p = q

def Forced (standard : P → X) (profile : X → R) (x : X) (p : P) :=
  ∀ believes, Anchored standard believes → Parity profile believes → believes x p

theorem least_parity (standard : P → X) (profile : X → R) :
    Parity profile (Least standard profile) :=
  fun _ _ h _ => ⟨fun eq => h.symm.trans eq, fun eq => h.trans eq⟩

theorem anchor_criterion (standard : P → X) (profile : X → R) :
    (∃ b, Anchored standard b ∧ Parity profile b) ↔ Separates standard profile := by
  constructor
  · rintro ⟨b,a,h⟩ p q eq
    exact (a p q).mp ((h _ _ eq q).mpr ((a q q).mpr rfl))
  · intro h
    exact ⟨Least standard profile,
      fun p q => ⟨h p q,fun eq => congrArg (profile ∘ standard) eq⟩,least_parity _ _⟩

theorem parity_criterion {standard : P → X} {profile : X → R}
    (h : Separates standard profile) (x : X) (p : P) :
    Forced standard profile x p ↔ profile x = profile (standard p) := by
  constructor
  · intro f
    exact f (Least standard profile)
      (fun u v => ⟨h u v,fun eq => congrArg (profile ∘ standard) eq⟩) (least_parity _ _)
  · intro eq _ a par
    exact (par _ _ eq p).mpr ((a p p).mpr rfl)

-- Adding a functional distinction can remove a forced attribution.
theorem refine_profile {standard : P → X} {profile : X → R}
    (h : Separates standard profile) {A : Type} (feature : X → A) :
    Separates standard (fun x => (profile x,feature x)) :=
  fun p q eq => h p q (congrArg Prod.fst eq)

-- A single stored answer. "entered" records a write caused by the
-- subject's own conscious endorsement. "supplied" is a trusted source.
inductive Record where
  | entered (n : Nat)
  | supplied (n : Nat)
open Record

def value : Record → Nat
  | entered n | supplied n => n

def endorsed : Record → Bool
  | entered _ => true
  | supplied _ => false

structure Inside where
  internal : Option Record
  consults : Bool
  accessible : Bool
  trusts : Bool
  interference : Bool

structure Case where
  core : Inside
  outside : Option Record

def stored (x : Case) : Option Record :=
  match x.core.internal with
  | some r => some r
  | none => x.outside

-- Disposition when the answer matters. No standing belief is assumed.
def guide (x : Case) : Option Nat :=
  if x.core.consults && x.core.accessible && x.core.trusts
  then (stored x).map value else none

def history (x : Case) := (stored x).map endorsed
def withHistory (x : Case) := (guide x,history x)

def inga (n : Nat) : Case :=
  ⟨⟨some (entered n),true,true,true,true⟩,none⟩

def outsideCore : Inside := ⟨none,true,true,true,false⟩
def otto (n : Nat) : Case := ⟨outsideCore,some (entered n)⟩
def directory (n : Nat) : Case := ⟨outsideCore,some (supplied n)⟩
def removed : Case := ⟨outsideCore,none⟩

theorem distinguished : Separates inga guide :=
  fun _ _ h => Option.some.inj h

theorem role_iff (x : Case) (n : Nat) :
    Forced inga guide x n ↔
    x.core.consults = true ∧ x.core.accessible = true ∧ x.core.trusts = true ∧
    ∃ r, stored x = some r ∧ value r = n := by
  rw [parity_criterion distinguished]
  change guide x = some n ↔ _
  unfold guide
  cases h : stored x with
  | none => simp
  | some r =>
    cases hc : x.core.consults <;> cases ha : x.core.accessible <;>
      cases ht : x.core.trusts <;> simp

theorem prior_criterion (x : Case) (n : Nat) :
    Forced inga withHistory x n ↔
    x.core.consults = true ∧ x.core.accessible = true ∧ x.core.trusts = true ∧
    stored x = some (entered n) := by
  rw [parity_criterion (show Separates inga withHistory from refine_profile distinguished history)]
  change (guide x,history x) = (some n,some true) ↔ _
  rw [Prod.mk.injEq]
  have a : guide x = some n ↔ _ :=
    (parity_criterion distinguished x n).symm.trans (role_iff x n)
  rw [a]
  unfold history
  cases h : stored x with
  | none => simp
  | some r =>
    cases r <;> simp [endorsed,value]

-- Twin Otto has the same inside and a distinct endorsed entry.
def Internal (b : Case → Nat → Prop) :=
  ∀ x y, x.core = y.core → ∀ n, b x n ↔ b y n

theorem twins {b : Case → Nat → Prop} (a : Anchored inga b) (p : Parity withHistory b) :
    b (otto 53) 53 ∧ b (otto 51) 51 ∧ ¬ b (otto 51) 53 ∧
    (otto 53).core = (otto 51).core ∧ ¬ Internal b ∧
    guide (otto 53) = some 53 ∧ guide removed = none := by
  have agree (x y : Nat) : b (otto x) y ↔ x = y :=
    (p (otto x) (inga x) rfl y).trans (a x y)
  have yes := (agree 53 53).mpr rfl
  have no : ¬ b (otto 51) 53 := fun h => (by decide : 51 ≠ 53) ((agree 51 53).mp h)
  exact ⟨yes,(agree 51 51).mpr rfl,no,rfl,
    fun h => no ((h (otto 53) (otto 51) rfl 53).mp yes),rfl,rfl⟩

theorem directory_contrast (n : Nat) :
    Forced inga guide (directory n) n ∧
    ¬ Forced inga withHistory (directory n) n ∧
    Forced inga withHistory (otto n) n ∧ ¬ Forced inga guide removed n := by
  refine ⟨(parity_criterion distinguished _ _).mpr rfl,?_,
    (prior_criterion _ _).mpr ⟨rfl,rfl,rfl,rfl⟩,?_⟩
  · intro h
    have bad := ((prior_criterion _ _).mp h).2.2.2
    cases bad
  · intro h
    have bad := (parity_criterion distinguished _ _).mp h
    cases bad

-- Rupert's negative-transfer challenge. One ordinary memory model
-- retains the old answer on the first attempt at a competing association.
-- The notebook model overwrites the old entry immediately.
def revise (x : Case) (n : Nat) : Case :=
  if x.core.interference then x
  else match x.core.internal with
    | some _ => ⟨{x.core with internal := some (entered n)},x.outside⟩
    | none => ⟨x.core,some (entered n)⟩

def afterChange (x : Case) := fun n => guide (revise x n)
def extendedTest (x : Case) := (withHistory x,afterChange x)

theorem interference_contrast (n : Nat) :
    Forced inga withHistory (otto n) n ∧
    guide (revise (otto n) (n+1)) = some (n+1) ∧
    guide (revise (inga n) (n+1)) = some n ∧
    ¬ Forced inga extendedTest (otto n) n ∧
    Anchored inga (Least inga extendedTest) ∧
    Parity extendedTest (Least inga extendedTest) := by
  have sep : Separates inga extendedTest :=
    refine_profile (refine_profile distinguished history) afterChange
  refine ⟨(directory_contrast n).2.2.1,rfl,rfl,?_,
    fun u v => ⟨sep u v,fun eq => congrArg (extendedTest ∘ inga) eq⟩,
    least_parity _ _⟩
  intro h
  have same := congrArg Prod.snd ((parity_criterion sep _ _).mp h)
  have bad : n+1 = n := Option.some.inj (congrFun same (n+1))
  omega

-- The more discriminating parity principle by itself does not even
-- settle the negative verdict. A coarser rule can still obey it.
theorem rival_verdicts (n : Nat) :
    ∃ b c : Case → Nat → Prop,
      Anchored inga b ∧ Anchored inga c ∧
      Parity extendedTest b ∧ Parity extendedTest c ∧
      b (otto n) n ∧ ¬ c (otto n) n := by
  have s : Separates inga withHistory := refine_profile distinguished history
  have t : Separates inga extendedTest := refine_profile s afterChange
  refine ⟨Least inga withHistory, Least inga extendedTest,
    fun u v => ⟨s u v,fun eq => congrArg (withHistory ∘ inga) eq⟩,
    (interference_contrast n).2.2.2.2.1,?_,least_parity _ _,rfl,?_⟩
  · exact fun x y eq => least_parity inga withHistory x y (congrArg Prod.fst eq)
  · exact fun eq => (interference_contrast n).2.2.2.1 ((parity_criterion t _ _).mpr eq)

/- A stronger interpretation of parity compares the whole pattern of
   responses to a fixed repertoire of interventions, including the present
   response at the empty list. -/
variable {E : Type}

def responses (out : X → R) (update : X → E → X) (x : X) : List E → R
  | [] => out x
  | e :: es => responses out update (update x e) es

def Matches (out : X → R) (update : X → E → X) (link : X → X → Prop) :=
  ∀ x y, link x y → out x = out y ∧ ∀ e, link (update x e) (update y e)

theorem response_separation {standard : P → X} {out : X → R} (sep : Separates standard out)
    (update : X → E → X) : Separates standard (responses out update) :=
  fun p q eq => sep p q (congrFun eq [])

theorem dynamic_criterion {standard : P → X} {out : X → R} (sep : Separates standard out)
    (update : X → E → X) (x : X) (p : P) :
    Forced standard (responses out update) x p ↔
      ∃ link : X → X → Prop, link x (standard p) ∧ Matches out update link := by
  rw [parity_criterion (response_separation sep update)]
  constructor
  · intro eq
    refine ⟨fun a b => responses out update a = responses out update b, eq, ?_⟩
    intro a b h
    exact ⟨congrFun h [], fun e => funext fun es => congrFun h (e :: es)⟩
  · rintro ⟨link,h,step⟩
    have all (es : List E) (a b : X) (ab : link a b) :
        responses out update a es = responses out update b es := by
      induction es generalizing a b with
      | nil => exact (step a b ab).1
      | cons e es ih => exact ih _ _ ((step a b ab).2 e)
    exact funext fun es => all es x (standard p) h

-- Same occasions of easy access and temporary interruption.
def access (x : Case) (available : Bool) : Case :=
  { x with core := { x.core with accessible := available } }

theorem matched_interruptions (n : Nat) :
    Forced inga (responses withHistory access) (otto n) n ∧
    guide (access (otto n) false) = none ∧
    guide (access (access (otto n) false) true) = some n := by
  refine ⟨(dynamic_criterion (refine_profile distinguished history) access _ _).mpr ?_, rfl, rfl⟩
  refine ⟨fun x y => ∃ b, x = access (otto n) b ∧ y = access (inga n) b,
    ⟨true, rfl, rfl⟩, ?_⟩
  rintro x y ⟨b,rfl,rfl⟩
  exact ⟨rfl, fun a => ⟨a,rfl,rfl⟩⟩

-- Give interference only one trial. Further attempts succeed.
def relearn (x : Case) (n : Nat) : Case :=
  let y := revise x n
  { y with core := { y.core with interference := false } }

theorem one_delay (n : Nat) :
    ¬ Forced inga (responses withHistory relearn) (otto n) n ∧
    guide (relearn (relearn (inga n) (n+1)) (n+1)) = some (n+1) ∧
    guide (relearn (relearn (otto n) (n+1)) (n+1)) = some (n+1) := by
  refine ⟨?_,rfl,rfl⟩
  intro h
  have sep := response_separation (refine_profile distinguished history) relearn
  have eq := (parity_criterion sep _ _).mp h
  have bad : n+1 = n := Option.some.inj (congrArg Prod.fst (congrFun eq [n+1]))
  omega

end Reconstruction

end Philosophy.Arguments.ExtendedMind
end
