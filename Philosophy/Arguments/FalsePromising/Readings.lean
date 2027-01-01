module

public import Philosophy.Arguments.FalsePromising.Reconstruction

/-!
# Kant — False promising

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.FalsePromising

/-!
## Alternative premises

Can prudent credit fail without knowledge of the maxim or the applicant’s need?
-/

namespace Alternatives
open Reconstruction
inductive Role where | clerk | applicant | other
inductive State where | actual | masked | honest
open Role State

def m : Market State Role where
  need w b := match b, w with
    | applicant, masked => false
    | applicant, _ => true
    | other, masked => true
    | _, _ => false
  promises _ _ := true
  sincere w b := match b, w with
    | applicant, honest => true
    | applicant, _ => false
    | _, _ => true

def tell : Signal State Role Bool := fun _ w => m.sincere w applicant
def blur : Signal State Role Unit := fun _ _ => ()

theorem control : m.Adopt actual ∧ m.Blocked (fun _ w => w) actual applicant := by
  have adopt : m.Adopt actual := by
    intro b hb
    cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction
  refine ⟨adopt, (m.public_failure (fun _ w => w) ?_ ?_).2⟩
  · intro i v h
    change v = actual at h
    exact h.symm ▸ adopt
  · intro i v h
    change v = actual at h
    subst v
    rfl

theorem narrow_refusal : tell clerk masked = tell clerk actual ∧
    ¬m.Adopt masked ∧ m.need masked applicant = false ∧
    m.need masked other = true ∧ m.sincere masked other = true ∧
    m.Blocked tell actual applicant ∧
    m.Prudent tell (m.Possible tell) ∧ m.Loan (m.Possible tell) actual other := by
  refine ⟨rfl, fun h => Bool.noConfusion (h other rfl).2, rfl,rfl,rfl,?_,
    fun _ _ _ t => t,rfl,clerk,(by intro h; cases h),actual,rfl,rfl,rfl⟩
  apply (m.obstruction tell rfl).mpr
  rintro i _ ⟨v, same, _, yes⟩
  exact Bool.noConfusion (yes.symm.trans (show m.sincere v applicant = false from same))

theorem lost_tell : m.sincere actual applicant = false ∧
    m.Prudent blur (m.Possible blur) ∧ m.Loan (m.Possible blur) actual applicant :=
  ⟨rfl,fun _ _ _ h => h,rfl,clerk,(by intro h; cases h),honest,rfl,rfl,rfl⟩

end Alternatives

/-!
## Boundary case

Can a perfect record of defaults establish that everyone in need promises insincerely?
-/

namespace Boundary
open Reconstruction Reconstruction.Bank Reconstruction.Bank.State

def logView (record : State → Bool) (n : Nat) (i : Bool) (w : State) :=
  (needOnly i w, List.replicate n (record w))

def paid (w : State) := decide (w = routine)
def intended (w : State) := market.sincere w true

theorem recognized (r : State → Bool) (n : Nat) :
    market.Recognized (logView r n) universal true :=
  fun i v e => secrecy.2.1 i v (congrArg Prod.fst e)

theorem repeats (r : State → Bool) (n : Nat) :
    logView r n false exception = logView r n false universal ↔
      n = 0 ∨ r exception = r universal := by
  cases n with
  | zero => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | succ n =>
    constructor
    · intro eq
      have e : List.replicate (n+1) (r exception) =
          List.replicate (n+1) (r universal) := congrArg Prod.snd eq
      rw [List.replicate_succ, List.replicate_succ] at e
      exact .inr (List.cons.inj e).1
    · rintro (zero | same)
      · cases zero
      · unfold logView
        rw [same]
        rfl

theorem separation (r : State → Bool) (n : Nat) :
    market.Blocked (logView r n) universal true ↔
      n ≠ 0 ∧ r exception ≠ r universal := by
  constructor
  · intro block
    have no : ¬ (n = 0 ∨ r exception = r universal) :=
      fun e => (market.obstruction _ (w := universal) (b := true) rfl).mp block false
        (by decide) ⟨exception,(repeats _ _).mpr e,rfl,rfl⟩
    exact ⟨fun z => no (.inl z),fun e => no (.inr e)⟩
  · rintro ⟨pos,d⟩
    have pub : market.Public (logView r n) universal := by
      intro i v e
      apply (adoption v).mpr
      intro h
      subst v
      cases i with
      | false =>
        rcases (repeats _ _).mp e with z | eq
        · exact pos z
        · exact d eq
      | true => cases (show needOnly true exception = needOnly true universal from congrArg Prod.fst e)
    exact (market.public_failure _ pub (recognized _ _)).2

def desk (r : State → Bool) (n : Nat) :=
  market.majority (logView r n) prior

theorem routine_credit (r : State → Bool) (n : Nat) :
    market.Prudent (logView r n) (desk r n) ∧
    market.Loan (desk r n) routine true := by
  refine ⟨market.majority_prudent _ _, rfl, false, by decide, ?_⟩
  have a : logView r n false universal ≠ logView r n false routine :=
    fun e => by cases (show needOnly false universal = needOnly false routine from congrArg Prod.fst e)
  have b : logView r n false exception ≠ logView r n false routine :=
    fun e => by cases (show needOnly false exception = needOnly false routine from congrArg Prod.fst e)
  simp [desk, Market.majority, Market.score, prior, a, b, market]

theorem indistinguishable (r : State → Bool) (n : Nat)
    (same : n = 0 ∨ r exception = r universal) :
    ¬ market.Public (logView r n) universal ∧
    market.Loan (desk r n) universal true := by
  have e := (repeats r n).mpr same
  refine ⟨fun pub => (adoption exception).mp (pub false exception e) rfl,
    one_lender.mpr ?_⟩
  have a : logView r n false routine ≠ logView r n false universal :=
    fun eq => by cases (show needOnly false routine = needOnly false universal from congrArg Prod.fst eq)
  simp [desk, Market.majority, Market.score, prior, e, a, market]

def oldAudit (previous : State → State) (w : State) := intended (previous w)

theorem default_history (n : Nat) :
    market.Adopt universal ∧ intended exception = true ∧ paid exception = false ∧
    paid universal = false ∧
    ¬ market.Public (logView paid n) universal ∧ market.Loan (desk paid n) universal true :=
  ⟨secrecy.1,rfl,rfl,rfl,indistinguishable _ _ (.inr rfl)⟩

theorem persistence (n : Nat) :
    market.Loan (desk intended 0) universal true ∧
    market.Blocked (logView (oldAudit id) (n+1)) universal true ∧
    ¬ market.Public (logView (oldAudit (fun _ => universal)) (n+1)) universal ∧
    market.Loan (desk (oldAudit (fun _ => universal)) (n+1)) universal true :=
  ⟨(indistinguishable _ _ (.inl rfl)).2, (separation _ _).mpr
    ⟨Nat.succ_ne_zero _, by decide⟩, indistinguishable _ _ (.inr rfl)⟩

theorem repayment_bridge (r : State → Bool) (n : Nat)
    (failed : r universal = false)
    (sufficient : ∀ w, intended w = true → r w = true) :
    market.Blocked (logView r (n+1)) universal true :=
  (separation _ _).mpr ⟨Nat.succ_ne_zero _, fun e => by
    have h := (sufficient exception rfl).symm.trans (e.trans failed)
    cases h⟩

theorem cautious (n : Nat) :
    let rule := market.majority (logView paid n) [universal,exception,routine]
    market.Prudent (logView paid n) rule ∧ ¬ market.Loan rule universal true ∧
    market.Loan rule routine true ∧ ¬ market.Blocked (logView paid n) universal true := by
  intro rule
  have a : logView paid n false routine ≠ logView paid n false universal :=
    fun e => by cases (show needOnly false routine = needOnly false universal from congrArg Prod.fst e)
  have b : logView paid n false exception ≠ logView paid n false routine :=
    fun e => by cases (show needOnly false exception = needOnly false routine from congrArg Prod.fst e)
  have e := (repeats paid n).mpr (.inr rfl)
  refine ⟨market.majority_prudent _ _, fun loan => ?_, ⟨rfl,false,by decide,?_⟩,
    fun h => ((separation _ _).mp h).2 rfl⟩
  · have h := one_lender.mp loan
    simp [rule, Market.majority, Market.score, e, a, market] at h
  · simp [rule, Market.majority, Market.score, Ne.symm a, b, market]
end Boundary

/-!
## Related arguments

Can a disbelieved promise still do the work the borrower needs?
-/

namespace Exchange
open Reconstruction

open Bank Bank.State Market

theorem initial :
    market.Public both universal ∧ market.Recognized both universal true ∧
    market.sincere universal true = false ∧
    (∀ pay, signalBased both pay → market.Prudent both (induced pay) →
       ¬ market.Loan (induced pay) universal true) ∧
    ¬ market.Possible both false universal true := by
  obtain ⟨pub,need,_⟩ := full_disclosure
  obtain ⟨⟨said,lie⟩,block⟩ := market.public_failure _ pub need
  exact ⟨pub,need,lie,(market.reliance_criterion _ said).mp block,
    (market.obstruction _ said).mp block false (by decide)⟩

-- actual uptake of the offer. A serious convention may recognize an insincere pledge.
inductive Uptake where | signed | credible
def binding (u : Uptake) (offer : Bool) (i : Bool) (s : State) (b : Bool) : Prop :=
  offer = true ∧ match u with
    | .signed => True
    | .credible => market.Possible both i s b

inductive Source where | none | asset | guarantor deriving DecidableEq
def resources : Source → Nat × Nat
  | .none => (0,0)
  | .asset => (1,0)
  | .guarantor => (0,1)
def recovers (r : Source) := 1 ≤ (resources r).1 + (resources r).2
def secured (u : Uptake) (r : Source) : Transfer State Bool :=
  fun offer i s b => binding u offer i s b ∧ recovers r

theorem public_terms (u : Uptake) (r : Source) :
    signalBased both (secured u r) := by
  intro i v w eq b offer
  cases u <;> simp [secured,binding,Possible,eq]

theorem institutional (u : Uptake) (r : Source) :
    market.Loan (induced (secured u r)) universal true ↔ u = .signed ∧ recovers r := by
  rw [one_lender]
  cases u <;> simp [induced,secured,binding,initial.2.2.2.2]

def allowed (u : Uptake) (r : Source) (pay : Transfer State Bool) :=
  signalBased both pay ∧ ∀ i w b, induced pay i w b →
    market.Possible both i w b ∨ (binding u true i w b ∧ recovers r)

theorem secured_allowed (u : Uptake) (r : Source) :
    allowed u r (secured u r) :=
  ⟨public_terms u r,fun _ _ _ h => .inr h.1⟩

theorem extended (u : Uptake) (r : Source) :
    (∃ pay, allowed u r pay ∧ market.Loan (induced pay) universal true) ↔
      u = .signed ∧ recovers r := by
  constructor
  · rintro ⟨pay,h,l⟩
    rcases h.2 _ _ _ (one_lender.mp l) with possible | ⟨ok,funds⟩
    · exact (initial.2.2.2.2 possible).elim
    cases u
    · exact ⟨rfl,funds⟩
    · exact (initial.2.2.2.2 ok.2).elim
  · exact fun t => ⟨_,secured_allowed u r,(institutional u r).mpr t⟩

theorem false_pledge :
    binding .signed true false universal true ∧ ¬ binding .credible true false universal true ∧
    market.Loan (induced (secured .signed .asset)) universal true ∧
    ¬ market.Prudent both (induced (secured .signed .asset)) ∧
    ¬ market.Loan (induced (secured .signed .none)) universal true ∧
    ¬ market.Loan (induced (secured .credible .guarantor)) universal true := by
  have gets := (institutional .signed .asset).mpr ⟨rfl,Nat.le_refl _⟩
  exact ⟨⟨rfl,trivial⟩,fun h => initial.2.2.2.2 h.2,gets,
    fun h => initial.2.2.2.1 _ (public_terms _ _) h gets,
    fun l => Nat.not_succ_le_zero _ ((institutional _ _).mp l).2,
    fun l => by cases ((institutional _ _).mp l).1⟩

def gained (u : Uptake) (r : Source) :=
  market.Loan (induced (secured u r)) universal true ∧ (resources r).1 = 0

theorem benefit (u : Uptake) (r : Source) :
    gained u r ↔ u = .signed ∧ r = .guarantor := by
  unfold gained
  rw [institutional]
  cases r <;> simp [resources,recovers]

theorem disclosure_matters :
    ¬ (∃ pay, allowed .credible .guarantor pay ∧
      market.Loan (induced pay) universal true) ∧
    (∃ pay, signalBased needOnly pay ∧ market.Prudent needOnly (induced pay) ∧
      market.Loan (induced pay) universal true) ∧
    ¬ market.Loan (induced (fun _ _ _ _ => recovers .guarantor)) universal true := by
  refine ⟨fun h => ?_,offer_matters,?_⟩
  · cases ((extended _ _).mp h).1
  · rintro ⟨_,_,_,p,n⟩; exact n p

-- A guarantor can pay and then recover that pound from the borrower.
def indemnity (guardsAgainstDeceit recourse : Bool) :=
  market.Loan (induced (secured (if guardsAgainstDeceit then .credible else .signed)
    .guarantor)) universal true ∧ recourse = false

theorem return_cost (screen recourse : Bool) :
    indemnity screen recourse ↔ screen = false ∧ recourse = false := by
  unfold indemnity
  rw [institutional]
  cases screen <;> simp [recovers,resources]

-- Sesardić's experiment. The funding rule can be conditional on the words alone.
def experiment : Transfer State Bool := fun offered _ _ _ => offered = true

theorem empirical :
    signalBased both experiment ∧ market.Loan (induced experiment) universal true ∧
    ¬ binding .credible true false universal true ∧
    ¬ allowed .signed .none experiment := by
  have loan : market.Loan (induced experiment) universal true :=
    one_lender.mpr ⟨rfl, by intro h; cases h⟩
  refine ⟨fun _ _ _ _ _ _ => Iff.rfl,loan,false_pledge.2.1,?_⟩
  intro h
  exact Nat.not_succ_le_zero _ ((extended .signed .none).mp ⟨_,h,loan⟩).2
end Exchange

end Philosophy.Arguments.FalsePromising
end
