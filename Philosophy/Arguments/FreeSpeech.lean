module

public import Philosophy.Arguments.FreeSpeech.Readings
public import Philosophy.Arguments.FreeSpeech.Comparison

/-!
# Mill — The case for free speech

Classify the obligation affected by the act urged before denying protection to disinterested
counsel.
-/

@[expose] public section
namespace Philosophy.Arguments.FreeSpeech

namespace Revision
open Comparison

open Reconstruction
structure Funds where
  balance : Nat
  due : Nat
  release : Nat
  stake : Nat
  funded : due ≤ balance
  agreed : release ≤ due
  affordable : stake ≤ balance

def honors (m : Funds) :=
  ∃ payment reserve, payment + m.release = m.due ∧
    payment + reserve + m.stake = m.balance
def breach (m : Funds) := ¬honors m

theorem line (m : Funds) :
    breach m ↔ m.stake + m.due > m.balance + m.release := by
  have h := m.agreed
  constructor
  · intro n
    apply Nat.lt_of_not_ge
    exact fun t => n ⟨m.due-m.release,m.balance-m.stake-(m.due-m.release),
      by omega,by omega⟩
  rintro g ⟨u,v,l,k⟩
  omega

def free : Funds := ⟨100,0,0,90,by decide,by decide,by decide⟩
def held : Funds := ⟨100,100,0,90,by decide,by decide,by decide⟩
def allowed : Funds := ⟨100,100,90,90,by decide,by decide,by decide⟩
def reserve : Funds := ⟨100,10,0,90,by decide,by decide,by decide⟩

abbrev urge := outside false
def liable (m : Funds) (a : Act) := function a ∧ breach m

theorem same : threat urge ∧ function urge ∧
    Answerable (view topic (· = urge)) id :=
  ⟨rfl,rfl,(preservation function (.inr rfl) urge).1⟩

theorem contrast : ¬liable free urge ∧ liable held urge ∧
    ¬liable allowed urge ∧ ¬liable reserve urge := by
  simp [liable,line,free,held,allowed,reserve,urge,function,outside]

theorem obstruction : ¬ ∃ f : Basis, ∀ m, liable m urge ↔ f urge :=
  fun ⟨_,h⟩ => contrast.1 ((h free).mpr ((h held).mp contrast.2.1))

theorem prudent :
    liable held ⟨false,false,true⟩ ∧ ¬threat ⟨false,false,true⟩ ∧
    threat report ∧ ¬liable held report :=
  ⟨⟨rfl,contrast.2.1.2⟩,Bool.false_ne_true,local_rows.2.1,fun t => local_rows.2.2 t.1⟩

def eligible (wrong : Prop) (a : Act) := function a ∧ wrong
def penal (wrong : Prop) (r : Record) := eligible wrong r.act ∧ warrant r

theorem note_again (r : Record) :
    penal True r ↔ note function r := by
  rw [(fault_line r).1]
  exact ⟨And.right,fun t => ⟨⟨t.1,trivial⟩,t⟩⟩

theorem sheltered (b : Prop) (a : Act) :
    Answerable (view topic (fun x => x = safeCopy a ∧ immunized (eligible b) x)) id := by
  rw [gain]
  exact ⟨_,rfl,fun t => Bool.false_ne_true t.1⟩

theorem return_act (a : Act) (w : Prop) (h : function a → w) :
    eligible w a ↔ function a :=
  ⟨And.left,fun t => ⟨t,h t⟩⟩

theorem former : ¬eligible True general ∧ (∀ b, eligible True (outside b)) ∧
    ¬eligible True report ∧
    (∀ r, ¬function r.act → ¬penal True r) ∧
    (∀ r, r.overt = false → ¬penal True r) ∧
    (∀ r, r.probable = false → ¬penal True r) ∧
    (∀ r, r.defensiveAuthority = false → ¬penal True r) ∧
    (∀ r, threat r.act → function r.act → r.overt = true →
      r.probable = true → r.defensiveAuthority = true → penal True r) := by
  have h := local_rows.1 function (.inr rfl)
  simp only [note_again,eligible,and_true]
  exact ⟨h.1,h.2.1,local_rows.2.2,review function (.inr rfl)⟩

def identified (m : Funds) (taken : Nat) :=
  taken ≤ m.stake ∧ taken ≤ m.due ∧ m.stake - taken ≤ m.balance - m.due
def misuse (m : Funds) (taken : Nat) := m.release < taken

theorem completion (m : Funds) :
    breach m ↔ ∀ taken, identified m taken → misuse m taken := by
  rw [line]
  have h := m.funded
  have a := m.affordable
  unfold identified misuse
  constructor
  · intros
    omega
  intro q
  have t := q (m.stake - (m.balance - m.due)) (by omega)
  omega

theorem earmarked :
    identified reserve 0 ∧ identified reserve 10 ∧ ¬breach reserve ∧
    ¬eligible (misuse reserve 0) urge ∧ eligible (misuse reserve 10) urge ∧
    identified allowed 90 ∧ ¬eligible (misuse allowed 90) urge := by
  simp [identified,reserve,line,eligible,misuse,urge,outside,function,allowed]

theorem specified :
    identified free 0 ∧ identified held 90 ∧
    ¬eligible (misuse free 0) urge ∧ eligible (misuse held 90) urge := by
  simp [identified,free,held,eligible,misuse,urge,outside,function]

def thirdRisk (m : Funds) (t : Nat) (a : Act) := threat a ∧ misuse m t
theorem narrowed :
    ¬thirdRisk free 0 urge ∧ thirdRisk held 90 urge ∧
    thirdRisk held 90 report ∧ ¬eligible (misuse held 90) report ∧
    ¬thirdRisk held 90 ⟨false,false,true⟩ ∧
    eligible (misuse held 90) ⟨false,false,true⟩ :=
  ⟨fun h => Nat.lt_irrefl 0 h.2,⟨rfl,specified.2.2.2.2⟩,
    ⟨rfl,specified.2.2.2.2⟩,fun h => local_rows.2.2 h.1,
    fun h => Bool.false_ne_true h.1,⟨rfl,specified.2.2.2.2⟩⟩

end Revision

end Philosophy.Arguments.FreeSpeech
end
