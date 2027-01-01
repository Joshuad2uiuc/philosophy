module

public import Philosophy.Arguments.Violinist.Reconstruction

/-!
# Thomson — The violinist

Can need and the origin of dependence warrant demanding continued aid from this host?
-/

@[expose] public section
namespace Philosophy.Arguments.Violinist

namespace Comparison
open Reconstruction

inductive Reading where | assumeOnly | preventable | repair | responsibility deriving DecidableEq
open Reading
-- The effect of declining the original action on the same person.
inductive OtherHistory where | noBirth | earlyDeath | healthy | alsoDependent deriving DecidableEq
open OtherHistory
structure Origin where
  assured : Bool := false
  voluntary : Bool := false
  foreseen : Bool := false
  otherwise : OtherHistory := alsoDependent
  withoutHelp : Int := 0
  withHelp : Int := 0
  injury : Bool := false

def imposed : Origin := {}
def pledged : Origin := {assured := true}
def sole : Origin := {voluntary := true,foreseen := true,otherwise := earlyDeath, withoutHelp := 2, withHelp := 5}
def safer : Origin := {sole with otherwise := healthy}
def decline : Origin := {sole with withoutHelp := -1}
def crash : Origin := {sole with injury := true}
def createLife : Origin := {sole with otherwise := noBirth,withoutHelp := 0,withHelp := 0}

def caused (o : Origin) := o.voluntary && o.foreseen
def loss (o : Origin) := o.otherwise != noBirth && decide (o.withoutHelp < 0) &&
  decide (0 ≤ o.withHelp)
def due (m : Reading) (o : Origin) :=
  o.assured || (caused o && m != assumeOnly && o.otherwise == healthy)
def additional (m : Reading) (o : Origin) :=
  caused o && (((m == repair || m == responsibility) && loss o) ||
    (m == responsibility && (o.injury || o.otherwise == noBirth)))
-- On each rescue-only contract use the archive's absolute flag to
-- require survival by any available means. No personal time is pledged.
def policy (m : Reading) (o : Origin) : Policy := ⟨due m o,false,1⟩
def caseOf (n : Nat) (backup : Bool) : Situation := ⟨n,backup,[],false⟩
def Just (m : Reading) (o : Origin) (n : Nat) (b : Bool) :=
  Respects (policy m o) (caseOf n b)
def Free (m : Reading) (o : Origin) (n : Nat) (b : Bool) (a : Plan) :=
  Allowed (policy m o) (caseOf n b) a ∧ (additional m o = true → Saved (caseOf n b) a)
def Title (m : Reading) (o : Origin) (n : Nat) (b : Bool) :=
  ∀ a, Just m o n b a → Use n a
def Must (m : Reading) (o : Origin) (n : Nat) (b : Bool) :=
  ∀ a, Free m o n b a → Use n a

theorem feasible (m : Reading) (o : Origin) (n : Nat) (b : Bool) :
    Free m o n b (stopAfter n) ∧ Just m o n b (stopAfter n) :=
  ⟨⟨(admissible _ _).1,fun _ => (can_save _).2⟩,(admissible _ _).1.1⟩

theorem claim (m : Reading) (o : Origin) (n : Nat) (b : Bool) (pos : 0 < n) :
    Title m o n b ↔ b = false ∧ due m o = true := by
  change Claim (policy m o) (caseOf n b) (Use n) ↔ _
  rw [claim_iff]
  unfold directedMinimum title
  simp [caseOf,policy,ledger]
  cases b <;> cases e : due m o <;> simp <;> omega

theorem separation_test (m : Reading) (o : Origin) (n : Nat) (b : Bool) :
    Free m o n b release ↔ b = true ∨
    (1 < n ∧ due m o = false ∧ additional m o = false) ∨ n = 0 := by
  unfold Free
  rw [allowed_iff]
  simp [release,stopAfter,SafeMethod,Saved,moralMinimum,directedMinimum,
    caseOf,policy,title,ledger]
  cases b <;> cases e : due m o <;> cases f : additional m o <;> by_cases h : n ≤ 1 <;> simp [h] <;> omega

theorem duty (m : Reading) (o : Origin) (n : Nat) (b : Bool) (pos : 0 < n) :
    Must m o n b ↔ b = false ∧
      (n ≤ 1 ∨ due m o = true ∨ additional m o = true) := by
  constructor
  · intro all
    have no : ¬ Free m o n b release := by
      intro h
      have k := all _ h
      change n ≤ 0 at k
      omega
    rw [separation_test] at no
    cases b <;> cases e : due m o <;> cases f : additional m o <;> simp_all <;> omega
  · rintro ⟨rfl,small|title|more⟩ a h
    · obtain ⟨_,p|p⟩ := h.1.2 small
      · cases p.1
      · exact p
    · exact (claim m o n _ pos).mpr ⟨rfl,title⟩ a h.1.1
    · obtain ⟨_,p|p⟩ := h.2 more
      · cases p.1
      · exact p

theorem controls (m : Reading) :
    ¬ Title m imposed 9 false ∧ Must m imposed 1 false ∧
    ¬ Title m imposed 1 false ∧ Title m pledged 9 false ∧
    ¬ Title m pledged 9 true ∧ Free m pledged 9 true release ∧
    Free m imposed 9 false release ∧ ¬ Must m sole 9 false := by
  rw [claim _ _ _ _ (by decide),duty _ _ _ _ (by decide),
    claim _ _ _ _ (by decide),claim _ _ _ _ (by decide),claim _ _ _ _ (by decide),
    separation_test,separation_test,duty _ _ _ _ (by decide)]
  cases m <;> decide

theorem disputed (m : Reading) :
    (Must m safer 9 false ↔ m ≠ assumeOnly) ∧
    (Must m decline 9 false ↔ m = repair ∨ m = responsibility) ∧
    (Must m crash 9 false ↔ m = responsibility) ∧
    (Must m createLife 9 false ↔ m = responsibility) := by
  rw [duty _ _ _ _ (by decide),duty _ _ _ _ (by decide),
    duty _ _ _ _ (by decide),duty _ _ _ _ (by decide)]
  cases m <;> decide

theorem no_extra (m : Reading) (o : Origin) (n : Nat) (b : Bool)
    (a : Plan) (h : a.additionalHarm = true) : ¬ Free m o n b a :=
  fun f => Bool.noConfusion (h.symm.trans f.1.1.2.2.1)

theorem cost (o : Origin) (n : Nat) (long : 1 < n) :
    (Must repair o n false ∧ ¬ Must preventable o n false) ↔
    (o.assured = false ∧ caused o = true ∧ o.otherwise ≠ healthy ∧ loss o = true) := by
  rw [duty _ _ _ _ (by omega),duty _ _ _ _ (by omega)]
  have notSmall : ¬ n ≤ 1 := by omega
  simp [due,additional,notSmall]
  cases o.assured <;> cases caused o <;> cases o.otherwise <;> simp

theorem difference :
    Must repair decline 9 false ∧ ¬ Title repair decline 9 false ∧
    Title repair safer 9 false ∧ ¬ Must repair decline 9 true ∧
    ¬ Must repair {decline with withHelp := -1} 9 false := by
  rw [duty _ _ _ _ (by decide),claim _ _ _ _ (by decide),claim _ _ _ _ (by decide),
    duty _ _ _ _ (by decide),duty _ _ _ _ (by decide)]
  decide

-- Baseline welfare uses omission, even if a better treatment is available.
-- Entries in the alternative treatment menu name patient and chooser.
structure OptionAct where
  recipient : Nat
  chooser : Nat
  result : OtherHistory
  known : Bool

def fit (a : OptionAct) := a.recipient == 0 && a.chooser == 0 &&
  a.result == healthy && a.known
def assess (o : Origin) (options : List OptionAct) : Origin :=
  if o.otherwise == noBirth then o
  else {o with otherwise := if options.any fit then healthy else o.otherwise}
def cure : OptionAct := ⟨0,0,healthy,true⟩

theorem treatment (o : Origin) (opts : List OptionAct) (ext : o.otherwise ≠ noBirth) :
    (assess o opts).otherwise = healthy ↔
      (∃ a, a ∈ opts ∧ a.recipient = 0 ∧ a.chooser = 0 ∧ a.result = healthy ∧
        a.known = true) ∨ o.otherwise = healthy := by
  simp [assess,ext,fit,List.any_eq_true]
  grind

theorem independent_loss (o : Origin) (opts : List OptionAct) :
    loss (assess o opts) = loss o := by
  unfold assess
  split
  · rfl
  · rename_i h
    cases e : opts.any fit <;> simp [loss,e] at *
    grind

theorem separate_times :
    ¬ Must repair (assess sole []) 9 false ∧
    ¬ Must repair (assess sole [{cure with recipient := 1}]) 9 false ∧
    ¬ Must repair (assess sole [{cure with chooser := 1}]) 9 false ∧
    Must repair (assess sole [cure]) 9 false ∧
    ¬ Title repair (assess sole [cure]) 9 true ∧
    Claim (policy repair (assess sole [cure])) (caseOf 9 true) (Saved (caseOf 9 true)) ∧
    Free repair (assess sole [cure]) 9 true release := by
  rw [duty _ _ _ _ (by decide),duty _ _ _ _ (by decide),duty _ _ _ _ (by decide),
    duty _ _ _ _ (by decide),claim _ _ _ _ (by decide),separation_test]
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
  intro a h
  exact h.2.2.2 _ (can_save _).1 (can_save _).2 (.inr rfl)

theorem menu_replay :
    ¬ Title repair (assess imposed []) 9 false ∧ Must repair (assess imposed []) 1 false ∧
    ¬ Title repair (assess imposed []) 1 false ∧ Title repair (assess pledged []) 9 false ∧
    ¬ Title repair (assess pledged []) 9 true ∧ ¬ Must repair (assess sole []) 9 false ∧
    Must repair (assess sole [cure]) 9 false ∧ Must repair (assess decline []) 9 false ∧
    ¬ Must repair (assess crash []) 9 false ∧ ¬ Must repair (assess createLife []) 9 false := by
  have h := controls repair
  have v := disputed repair
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2,
    v.1.mpr (by decide),v.2.1.mpr (by decide),
    fun t => (show repair ≠ responsibility by decide) (v.2.2.1.mp t),
    fun t => (show repair ≠ responsibility by decide) (v.2.2.2.mp t)⟩

end Comparison

end Philosophy.Arguments.Violinist
end
