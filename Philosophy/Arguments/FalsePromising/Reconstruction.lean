module

public import Std

/-!
# Kant — False promising

If everyone in need promises repayment insincerely, must every lender realize what the borrower
is doing?
-/

@[expose] public section
namespace Philosophy.Arguments.FalsePromising

namespace Reconstruction

/- Every agent can be in either role. Need means taking oneself to be
   in need. 'promises' records the utterance, 'sincere' the intention. -/
structure Market (W P : Type) where
  need : W → P → Bool
  promises : W → P → Bool
  sincere : W → P → Bool

abbrev Signal (W P E : Type) := P → W → E
abbrev Policy (W P : Type) := P → W → P → Prop

namespace Market
variable {W P E : Type}
variable (m : Market W P) (view : Signal W P E)

-- Universal adoption of a conditional policy in one world.
def Adopt (w : W) := ∀ b, m.need w b = true →
  m.promises w b = true ∧ m.sincere w b = false

-- Everyone's observations entail adoption. No iteration of knowledge is required.
def Public (w : W) := ∀ i v, view i v = view i w → m.Adopt v

def Recognized (w : W) (b : P) := ∀ i v, view i v = view i w → m.need v b = true

def Possible (i : P) (w : W) (b : P) :=
  ∃ v, view i v = view i w ∧ m.promises v b = true ∧ m.sincere v b = true

-- Limit attention to credit on the strength of the promise.
def Prudent (policy : Policy W P) :=
  ∀ i w b, policy i w b → m.Possible view i w b

def Loan (policy : Policy W P) (w : W) (b : P) :=
  m.promises w b = true ∧ ∃ i, i ≠ b ∧ policy i w b

def Blocked (w : W) (b : P) :=
  ∀ policy, m.Prudent view policy → ¬m.Loan policy w b

theorem public_adoption (w : W) (b : P) (announced : m.Public view w) : m.Adopt w :=
  announced b w rfl

-- A criterion uniform over every lender policy satisfying the weak
-- prudence constraint. The converse uses the most permissive such policy.
theorem obstruction {w : W} {b : P} (said : m.promises w b = true) :
    m.Blocked view w b ↔ ∀ i, i ≠ b → ¬m.Possible view i w b := by
  constructor
  · intro all i other yes
    exact all (m.Possible view) (fun _ _ _ h => h) ⟨said,i,other,yes⟩
  · rintro none policy prudent ⟨_,i,other,yes⟩
    exact none i other (prudent _ _ _ yes)

-- If a false promise works despite adoption, a willing lender either
-- cannot tell that the rule holds or cannot tell that the borrower falls under it.
theorem escape {w : W} {b : P} {policy : Policy W P}
    (prudent : m.Prudent view policy) (loan : m.Loan policy w b) :
    ∃ i v, i ≠ b ∧ view i v = view i w ∧ m.promises v b = true ∧
      m.sincere v b = true ∧ (¬m.Adopt v ∨ m.need v b = false) := by
  obtain ⟨_,i,other,yes⟩ := loan
  obtain ⟨v,same,said,honest⟩ := prudent _ _ _ yes
  refine ⟨i,v,other,same,said,honest,?_⟩
  cases h : m.need v b with
  | false => exact .inr rfl
  | true =>
    left
    intro rule
    have lied := (rule b h).2
    simp [honest] at lied

theorem public_failure {w : W} {b : P} (announced : m.Public view w)
    (visible : m.Recognized view w b) :
    (m.promises w b = true ∧ m.sincere w b = false) ∧ m.Blocked view w b := by
  refine ⟨m.public_adoption view w b announced b (visible b _ rfl),?_⟩
  intro policy prudent loan
  obtain ⟨i,v,_,same,_,_,exception⟩ := m.escape view prudent loan
  rcases exception with violation | outside
  · exact violation (announced i v same)
  · simp [visible i v same] at outside

-- Vary the utterance explicitly, holding the background fixed. Credit made
-- available already in the no-offer arm does not depend on the promise.
abbrev Transfer (W P : Type) := Bool → Policy W P
def induced (pay : Transfer W P) : Policy W P :=
  fun i w b => pay true i w b ∧ ¬pay false i w b
def signalBased (pay : Transfer W P) : Prop :=
  ∀ i u v, view i u = view i v → ∀ b offer, pay offer i u b ↔ pay offer i v b

def contingent (rule : Policy W P) : Transfer W P :=
  fun offer i w b => offer = true ∧ rule i w b

theorem contingent_induces (rule : Policy W P) : induced (contingent rule) = rule := by
  funext i w b
  simp [induced, contingent]

theorem possible_uses_signal : signalBased view (contingent (m.Possible view)) := by
  intro i u v eq b offer
  simp only [contingent, Possible, eq]

-- Even with the extra informational and counterfactual constraints, exactly
-- the same applicants are blocked across all admissible responses.
theorem reliance_criterion {w : W} {b : P} (said : m.promises w b = true) :
    m.Blocked view w b ↔
    ∀ pay, signalBased view pay → m.Prudent view (induced pay) → ¬m.Loan (induced pay) w b := by
  constructor
  · exact fun h pay _ prudent => h (induced pay) prudent
  · intro blocked
    have h := blocked _ (m.possible_uses_signal view)
    rw [contingent_induces] at h
    exact (m.obstruction view said).mpr fun i other possible =>
      h (fun _ _ _ p => p) ⟨said,i,other,possible⟩

-- A specific policy. Repeated entries give a world greater prior weight.
-- Among matching promises each sincere case contributes +1, each false one -1.
variable [DecidableEq E]

def score (i : P) (w : W) (b : P) : List W → Int
  | [] => 0
  | v :: vs =>
    (if view i v = view i w ∧ m.promises v b = true then
       if m.sincere v b then 1 else -1
     else 0) + score i w b vs

theorem score_add (i : P) (w : W) (b : P) (xs ys : List W) :
    m.score view i w b (xs ++ ys) = m.score view i w b xs + m.score view i w b ys := by
  induction xs with
  | nil => simp [score]
  | cons _ _ ih => simp [score,ih,Int.add_assoc]

theorem weight (i : P) (w : W) (b : P) (n : Nat) (v : W) :
    m.score view i w b (List.replicate n v) =
      (n : Int) * m.score view i w b [v] := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [List.replicate_succ, score, ih]
    simp only [score,Int.add_zero,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

def majority (prior : List W) : Policy W P :=
  fun i w b => 0 < m.score view i w b prior

theorem majority_uses_signal (prior : List W) :
    signalBased view (contingent (m.majority view prior)) := by
  intro i u v same b offer
  have equal : m.score view i u b prior = m.score view i v b prior := by
    induction prior with
    | nil => rfl
    | cons _ _ ih => simp only [score,same,ih]
  simp only [contingent,majority,equal]

theorem majority_prudent (prior : List W) : m.Prudent view (m.majority view prior) := by
  intro i w b
  unfold majority
  induction prior with
  | nil => simp [score]
  | cons v vs ih =>
    rw [score]
    split
    · rename_i h
      split
      · exact fun _ => ⟨v,h.1,h.2,‹_›⟩
      · intro yes
        exact ih (by omega)
    · intro yes
      exact ih (by omega)

end Market

namespace Bank
-- true is the applicant and false the other agent. In the exception
-- the applicant is sincere despite need. In routine credit the applicant
-- is sincere outside need. The other agent always follows the maxim.
inductive State where
  | universal | exception | routine
  deriving DecidableEq
open State

def market : Market State Bool where
  need w b := !(b && decide (w = routine))
  promises _ _ := true
  sincere w b := b && decide (w ≠ universal)

def prior := [universal,exception,exception,routine,routine]

-- Each agent knows their own circumstances and intentions.
def own (i : Bool) (w : State) := (market.need w i,market.sincere w i)

def needOnly (i : Bool) (w : State) := (own i w,market.need w true)
def ruleOnly (i : Bool) (w : State) := (own i w,decide (w ≠ exception))
def both (i : Bool) (w : State) := (ruleOnly i w,needOnly i w)

theorem adoption (w : State) : market.Adopt w ↔ w ≠ exception := by
  cases w <;> simp [Market.Adopt, market, Bool.forall_bool]

def weights (bad exceptionCount routineCount : Nat) :=
  List.replicate bad universal ++ List.replicate exceptionCount exception ++
    List.replicate routineCount routine

theorem one_lender {policy : Policy State Bool} :
    market.Loan policy universal true ↔ policy false universal true := by
  constructor
  · rintro ⟨_,i,other,yes⟩
    cases i with
    | true => exact False.elim (other rfl)
    | false => exact yes
  · exact fun h => ⟨rfl,false,by decide,h⟩

theorem credit_boundary (d e r : Nat) :
    (market.Loan (market.majority needOnly (weights d e r)) universal true ↔ d < e) ∧
    (market.Loan (market.majority ruleOnly (weights d e r)) universal true ↔ d < r) := by
  simp only [one_lender,Market.majority,weights,Market.score_add,Market.weight]
  change (0 < (d : Int) * (-1) + e * 1 + r * 0 ↔ d < e) ∧
    (0 < (d : Int) * (-1) + e * 0 + r * 1 ↔ d < r)
  omega

theorem secrecy :
    market.Adopt universal ∧ market.Recognized needOnly universal true ∧
    ¬market.Public needOnly universal ∧
    market.Prudent needOnly (market.majority needOnly prior) ∧
    market.Loan (market.majority needOnly prior) universal true := by
  refine ⟨(adoption _).mpr (by decide),fun _ _ h => congrArg Prod.snd h,?_,
    market.majority_prudent _ _,rfl,false,by decide,?_⟩
  · exact fun announced => (adoption exception).mp (announced false exception rfl) rfl
  · change 0 < market.score needOnly false universal true prior
    decide

theorem rule_known : market.Public ruleOnly universal := by
  intro i v e
  exact (adoption _).mpr (of_decide_eq_true (congrArg Prod.snd e))

theorem hidden_need :
    market.Public ruleOnly universal ∧ market.need universal true = true ∧
    ¬market.Recognized ruleOnly universal true ∧
    market.Prudent ruleOnly (market.majority ruleOnly prior) ∧
    market.Loan (market.majority ruleOnly prior) universal true := by
  refine ⟨rule_known,rfl,?_,market.majority_prudent _ _,rfl,false,by decide,?_⟩
  · intro visible
    have no : market.need routine true = true := visible false routine rfl
    cases no
  · change 0 < market.score ruleOnly false universal true prior
    decide

theorem full_disclosure :
    market.Public both universal ∧ market.Recognized both universal true ∧
    market.Blocked both universal true ∧
    ¬market.Loan (market.majority both prior) universal true := by
  have law : market.Public both universal :=
    fun i v e => rule_known i v (congrArg Prod.fst e)
  have trigger : market.Recognized both universal true :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.snd e)
  have fails := (market.public_failure both law trigger).2
  exact ⟨law,trigger,fails,fails _ (market.majority_prudent _ _)⟩

theorem offer_matters :
    ∃ pay, Market.signalBased needOnly pay ∧
      market.Prudent needOnly (Market.induced pay) ∧
      market.Loan (Market.induced pay) universal true := by
  refine ⟨Market.contingent (market.majority needOnly prior),
    market.majority_uses_signal needOnly prior,?_⟩
  rw [Market.contingent_induces]
  exact secrecy.2.2.2

-- With a separate motive, transfer can occur despite full disclosure.
theorem unconditional_gift :
    ∃ pay, Market.signalBased both pay ∧ market.Prudent both (Market.induced pay) ∧
      pay true false universal true ∧ pay false false universal true ∧
      ¬market.Loan (Market.induced pay) universal true := by
  refine ⟨fun _ _ _ _ => True,fun _ _ _ _ _ _ => Iff.rfl,?_,trivial,trivial,?_⟩
  · exact fun _ _ _ p => (p.2 trivial).elim
  · rintro ⟨_,_,_,h⟩
    exact h.2 trivial

end Bank

-- The applicant (0) is known individually to deceive. Agent 1 cannot
-- tell whether a third agent (2) has also adopted the maxim.
namespace Warning

def credit : Market Bool Nat where
  need _ _ := true
  promises _ _ := true
  sincere w b := !w && decide (b = 2)

def signal (i : Nat) (w : Bool) := credit.sincere w i

theorem local_failure :
    credit.Adopt true ∧ signal 1 true = signal 1 false ∧
    ¬credit.Public signal true ∧ credit.Blocked signal true 0 := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,rfl,?_,(credit.obstruction signal rfl).mpr ?_⟩
  · intro law
    have bad := (law 1 false rfl 2 rfl).2
    cases bad
  · rintro _ _ ⟨v,_,_,good⟩
    simp [credit] at good

end Warning
end Reconstruction

end Philosophy.Arguments.FalsePromising
end
