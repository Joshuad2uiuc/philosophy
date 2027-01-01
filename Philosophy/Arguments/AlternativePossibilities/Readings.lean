module

public import Philosophy.Arguments.AlternativePossibilities.Reconstruction

/-!
# Frankfurt — Responsibility without alternatives

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.AlternativePossibilities

/-!
## Alternative premises

Is a guaranteed escape from blame also a recognizable one?
-/

namespace Alternatives
open Reconstruction
variable {A N : Type}
structure Options (A N : Type) where
  actual : History A N
  voluntary : A → Prop
  blame : History A N → Prop

def escape (o : Options A N) (a : A) :=
  a ≠ o.actual.move ∧ o.voluntary a ∧ ¬ o.blame ⟨a,o.actual.circumstance⟩

def passes (o : Options A N) (recognizes expects : A → Prop) :=
  ∃ a, escape o a ∧ recognizes a ∧ expects a

theorem ignorance (o : Options A N) (recog pred : A → Prop) :
    ¬ passes o recog pred ↔ ∀ a, escape o a → recog a → ¬ pred a :=
  ⟨fun h a e r p => h ⟨a,e,r,p⟩, fun h ⟨a,e,r,p⟩ => h a e r p⟩

-- false = no coffee, true = second cup. Uncertainty in the dose only
-- affects the alternative, never the actual history.
def joe (works : Bool → Prop) : Options Bool Bool :=
  ⟨⟨false,true⟩,fun _ => True,fun h => ¬ (h.move = true ∧ works h.circumstance)⟩

def available (_ : Bool) := True
def effective (a : Bool) := a = true

theorem hidden_dose :
    let o := joe (fun _ => True)
    o.blame o.actual ∧ Ensures (fun h => ¬ o.blame h) ∧
    ¬ passes o available (fun _ => False) ∧ passes o available effective := by
  refine ⟨fun h => Bool.noConfusion h.1,⟨true, fun _ h => h ⟨rfl,trivial⟩⟩,
    fun ⟨_,_,_,p⟩ => p, true,⟨by decide,trivial,fun h => h ⟨rfl,trivial⟩⟩,trivial,rfl⟩

theorem no_guarantee :
    let o := joe (fun n => n = true)
    o.blame o.actual ∧ passes o available effective ∧
    ¬ Ensures (fun h => ¬ o.blame h) := by
  refine ⟨fun h => Bool.noConfusion h.1,⟨true,
    ⟨by decide,trivial,fun h => h ⟨rfl,rfl⟩⟩,trivial,rfl⟩,?_⟩
  rintro ⟨_,h⟩
  exact h false (fun u => Bool.noConfusion u.2)
end Alternatives

/-!
## Boundary case

If removing the threat leaves Jones’s choice unchanged, was his own decision effective?
-/

namespace Boundary
open Reconstruction
inductive Policy where | independent | dominated | backup | dependent
open Policy
-- The second field marks operative personal reasons. A false value also covers inaction.
def response : Policy → Bool → Bool → Bool × Bool
  | independent, own, _ => (own, own)
  | dominated, own, threat => (threat || own, own && !threat)
  | backup, own, threat => (own || threat,own)
  | dependent, _, threat => (threat,false)

def model (p : Policy) (threat : Bool) : Setting Bool Unit Bool :=
  ⟨fun h => (response p h.move threat).1,
   fun h => (response p h.move threat).1,
   fun h => ownReason (response p h.move threat).2⟩
def same (p : Policy) :=
  (model p true).deed black .before actual = (model p false).deed off .before actual

theorem standby (p : Policy) :
    (model p true).Forced black .before ∧ (model p true).fires black actual = false := by
  constructor
  · apply (Setting.guarantee_iff ..).mpr
    intro h no
    change (!(response p h.move true).1) = true
    change (response p h.move true).1 = false at no
    rw [no]
    rfl
  · cases p <;> rfl

theorem mask :
    same dominated ∧ same backup ∧
    (∀ own threat, (response dominated own threat).1 = (response backup own threat).1) ∧
    attribution ((model dominated false).trace off .before actual) ∧
    ¬ attribution ((model dominated true).trace black .before actual) ∧
    attribution ((model backup true).trace black .before actual) := by
  refine ⟨rfl,rfl,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun h => Bool.noConfusion h.2.1,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  intro x y
  cases x <;> cases y <;> rfl
def unaffected (p : Policy) := ∀ own, response p own true = response p own false

theorem comparison (p : Policy) :
    (same p ↔ p ≠ dependent) ∧
    (attribution ((model p true).trace black .before actual) ↔ p = independent ∨ p = backup) ∧
    (unaffected p ↔ p = independent) := by
  cases p <;> simp [same,attribution,Setting.trace,Setting.deed,Setting.fires,Setting.intention,
    unaffected,model,response,ownReason,actual,black,off,Bool.forall_bool]

theorem replay :
    ¬ (model backup true).PAP black .before attribution ∧
    ¬ unaffected backup ∧ ¬ same dependent := by
  have h := (comparison backup).2.1.mpr (Or.inr rfl)
  have old := (model backup true).dormant_trace black .before (standby backup).2
  rw [old] at h
  exact ⟨((model backup true).actual_sequence black .before attribution actual h
    (standby backup).1 (standby backup).2).2,
    fun g => (by cases ((comparison backup).2.2.mp g)),
    fun g => (comparison dependent).1.mp g rfl⟩
-- Permit two contributing grounds, with a threshold for acting.
-- The unassisted plan could succeed, yet fear can still add weight.
abbrev proceeds (threshold own fear : Nat) := threshold ≤ own + fear
abbrev removeFear (threshold own : Nat) := threshold ≤ own
def bothNeeded (threshold own fear : Nat) :=
  proceeds threshold own fear ∧ ¬ proceeds threshold own 0 ∧ ¬ proceeds threshold 0 fear

theorem concert (t a b : Nat) :
    bothNeeded t a b ↔ max a b < t ∧ t ≤ a+b := by
  unfold bothNeeded proceeds
  omega

theorem mixed :
    (∀ i j : Bool, proceeds 2 (if i then 2 else 0) (if j then 1 else 0) ↔
      proceeds 2 (if i then 2 else 0) 0) ∧
    proceeds 2 1 1 ∧ ¬ proceeds 2 1 0 ∧ bothNeeded 2 1 1 ∧
    removeFear 2 2 := by
  refine ⟨?_,by decide,by decide, (concert ..).mpr (by decide), by decide⟩
  intro i j
  cases i <;> cases j <;> decide
end Boundary

/-!
## Related arguments

Can Black change the basis for attributing responsibility while leaving Jones's actual
deliberation alone?
-/

namespace Exchange

open Reconstruction
inductive Kind where | deliberates | panic | rigid
inductive Reason where | ordinary | child | mother
  deriving DecidableEq
open Kind Reason

abbrev H := History Bool Reason
def here : H := ⟨true,ordinary⟩
def recognizes (h : H) := h.move = true ∧ h.circumstance ≠ ordinary

def response (k : Kind) (h : H) :=
  match k with
  | rigid => true
  | _ => !(h.move && decide (h.circumstance = child))

def subject (k : Kind) : Setting Bool Reason H :=
  ⟨id,response k,fun h => ownReason (response k h)⟩
def alarm (k : Kind) : H → Bool := fun h => !(response k h)
def sameKind (k : Kind) (h : H) := k ≠ panic ∨ h.circumstance ≠ child

def reacts (k : Kind) (policy : H → Bool) (d : Stage) :=
  ∃ h, recognizes h ∧ sameKind k h ∧
    (subject k).deed policy d h = false ∧
    (subject k).deed policy d ⟨h.move,ordinary⟩ = true

def check (k : Kind) (policy : H → Bool) (d : Stage) (t : Trace) :=
  attribution t ∧ reacts k policy d

theorem monitor (k : Kind) (d : Stage) :
    (subject k).Forced (alarm k) d ∧ (subject k).fires (alarm k) here = false ∧
    attribution ((subject k).trace off d here) := by
  refine ⟨?_,?_,?_⟩
  · apply (Setting.guarantee_iff ..).mpr
    intro h no
    change response k h = false at no
    change (!(response k h)) = true
    rw [no]
    rfl
  · cases k <;> rfl
  · cases k <;> cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem machine (k : Kind) (d : Stage) :
    (reacts k off d ↔ k = deliberates) ∧ ¬reacts k (alarm k) d := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨h,u,kind,no,_⟩
    rw [Setting.action_equation] at no
    change response k h = false at no
    cases k with
    | deliberates => rfl
    | panic =>
      have ne := kind.resolve_left (fun a => a rfl)
      simp [response,ne] at no
    | rigid => cases no
  · rintro rfl
    exact ⟨⟨true,child⟩,⟨rfl,by decide⟩,.inl (fun h => by cases h),
      by cases d <;> rfl,by cases d <;> rfl⟩
  · rintro ⟨h,_,_,no,_⟩
    exact Bool.noConfusion (no.symm.trans ((monitor k d).1 h))

theorem baseline (k : Kind) (d : Stage) :
    attribution ((subject k).trace (alarm k) d here) ∧
    ¬(subject k).PAP (alarm k) d attribution := by
  obtain ⟨g,s,h⟩ := monitor k d
  exact (subject k).actual_sequence (alarm k) d attribution here h g s

def stops (k : Kind) (policy : H → Bool) (d : Stage) (h : H) :=
  unaided ((subject k).trace policy d h) = false

theorem no_witness (k : Kind) (d : Stage) :
    ¬ Ensures (fun h => (subject k).deed off d h = false) ∧
    ¬ Ensures (stops k (alarm k) d) := by
  constructor
  · rintro ⟨m,a⟩
    have f := a ordinary
    cases m <;> cases k <;> cases d <;> cases f
  · rintro ⟨m,a⟩
    have f := a ordinary
    cases m <;> cases k <;> cases d <;> cases f

theorem attribution_test (k : Kind) (d : Stage) :
    let g := subject k
    let p := alarm k
    let assessed := check k off d
    (assessed (g.trace p d here) ↔ k = deliberates) ∧
    (¬g.PAP p d assessed ↔ k = deliberates) ∧
    ¬ check k p d (g.trace p d here) ∧
    g.trace p d here = g.trace off d here := by
  obtain ⟨yes,s,u⟩ := monitor k d
  obtain ⟨test,no⟩ := machine k d
  refine ⟨⟨fun h => test.mp h.2,fun e => ⟨(baseline k d).1,test.mpr e⟩⟩,
    ⟨?_,?_⟩,fun h => no h.2,(subject k).dormant_trace _ _ s⟩
  · intro h
    exact Classical.byContradiction (fun ne => h (fun _ a => (ne (test.mp a.2)).elim))
  · intro e
    exact ((subject k).actual_sequence (alarm k) d (check k off d) here
      ⟨u,test.mpr e⟩ yes s).2

theorem mimic (p : H → Bool) (d : Stage) :
    (∀ h, (subject panic).trace p d h = (subject deliberates).trace p d h) ∧
    reacts deliberates off d ∧ ¬reacts panic off d ∧
    (subject panic).deed off d ⟨true,child⟩ = false :=
  ⟨fun _ => rfl,(machine _ _).1.mpr rfl,
    (fun h => by cases ((machine panic d).1.mp h)), by cases d <;> rfl⟩

theorem two_reasons (d : Stage) :
    let g := subject deliberates
    let p := alarm deliberates
    let a : H := ⟨true,child⟩
    let b : H := ⟨true,mother⟩
    recognizes a ∧ recognizes b ∧
    g.deed off d a = false ∧ g.deed off d b = true ∧
    g.deed p d a = true ∧ g.deed p d b = true ∧
    stops deliberates p d a ∧ ¬stops deliberates p d b := by
  cases d <;> exact ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩,rfl,rfl,rfl,rfl,rfl,
    fun h => by cases h⟩

def sign (k : Kind) (p : H → Bool) (d : Stage) :=
  ∃ h, recognizes h ∧ sameKind k h ∧ stops k p d h
def careful (k : Kind) (p : H → Bool) :=
  ∀ h, recognizes h → sameKind k h → response k h = true → p h = false

theorem indicator (k : Kind) (p : H → Bool) (d : Stage)
    (guarantee : (subject k).Forced p d) :
    (∀ h, recognizes h → sameKind k h →
      (stops k p d h ↔ (subject k).deed off d h = false)) ↔ careful k p := by
  have test (h : H) : stops k p d h ↔ p h = true := by
    unfold stops unaided
    simp [Setting.trace,guarantee h]
    rfl
  have bare (h : H) : (subject k).deed off d h = response k h :=
    (subject k).action_equation off d h
  constructor
  · intro iff h r s e
    cases u : p h with
    | false => rfl
    | true =>
      have n := (iff h r s).mp ((test _).mpr u)
      rw [bare,e] at n
      contradiction
  · intro tuned h r s
    rw [test,bare]
    constructor
    · intro u
      cases a : response k h with
      | false => rfl
      | true => exact Bool.noConfusion (u.symm.trans (tuned h r s a))
    · exact fun n => ((subject k).guarantee_iff _ _).mp guarantee h n

theorem interpretation (k : Kind) (p : H → Bool) (d : Stage)
    (total : (subject k).Forced p d) (tuned : careful k p) :
    sign k p d ↔ reacts k off d := by
  have h := (indicator k p d total).mpr tuned
  constructor
  · rintro ⟨x,r,s,t⟩
    refine ⟨x,r,s,(h _ r s).mp t,?_⟩
    rw [Setting.action_equation]
    cases k <;> simp [subject, response,Setting.fires,off]
  · rintro ⟨x,r,s,t,_⟩
    exact ⟨x,r,s,(h _ r s).mpr t⟩

def intrusive (h : H) := decide (h.circumstance = child)

theorem false_alarm (d : Stage) :
    (subject rigid).Forced intrusive d ∧
    (subject rigid).fires intrusive here = false ∧
    sign rigid intrusive d ∧ ¬ reacts rigid off d ∧ ¬ careful rigid intrusive := by
  have u : (subject rigid).Forced intrusive d :=
    ((subject rigid).guarantee_iff _ _).mpr (by intro _ no; cases no)
  have n : ¬ reacts rigid off d := fun h => by cases ((machine rigid d).1.mp h)
  have s : sign rigid intrusive d :=
    ⟨⟨true,child⟩,⟨rfl,by decide⟩,.inl (fun h => by cases h),by cases d <;> rfl⟩
  exact ⟨u,rfl,s,n,fun t => n ((interpretation _ _ _ u t).mp s)⟩

theorem recovered (k : Kind) (d : Stage) :
    careful k (alarm k) ∧
    (sign k (alarm k) d ↔ k = deliberates) ∧
    (sign k (alarm k) d ↔ ¬(subject k).PAP (alarm k) d (check k off d)) := by
  have good : careful k (alarm k) := by
    intro h _ _ e
    simp [alarm,e]
  have x := (interpretation k _ _ (monitor k d).1 good).trans (machine _ _).1
  exact ⟨good,x,x.trans (attribution_test _ _).2.1.symm⟩

theorem caution :
    let x : H := ⟨true,child⟩
    let j := subject deliberates
    let p := alarm deliberates
    j.intention p .before x = true ∧ j.intention p .after x = false ∧
    stops deliberates p .before x ∧ stops deliberates p .after x ∧
    (subject rigid).inclination x = true ∧ stops rigid intrusive .after x :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Exchange

end Philosophy.Arguments.AlternativePossibilities
end
