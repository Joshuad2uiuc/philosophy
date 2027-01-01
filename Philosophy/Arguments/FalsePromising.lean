module

public import Philosophy.Arguments.FalsePromising.Readings
public import Philosophy.Arguments.FalsePromising.Comparison

/-!
# Kant — False promising

Retain the old feasibility tests for universalization. For the humanity question, assess the
agent’s ground for proceeding separately.
-/

@[expose] public section
namespace Philosophy.Arguments.FalsePromising

namespace Revision
open Comparison

open Comparison.Version
structure Occasion where
  signed : Bool
  knows : Bool
  free : Bool
  penalty : Bool

def agrees (x : Occasion) := x.signed = true ∧ x.knows = true ∧ x.free = true

structure Plan where
  principle : Occasion → Prop
  prudence : Occasion → Prop

def draw (p : Plan) (x : Occasion) (access : Prop) :=
  access ∧ p.principle x ∧ p.prudence x

def track (p : Plan) (x : Occasion) (grant : Bool → Prop) :=
  trial (draw p x (grant false)) (draw p x (grant true))

def honest : Occasion := ⟨true,true,true,false⟩
def refuse := { honest with signed := false }
def unguarded : Plan := ⟨fun _ => True,fun _ => True⟩
def principled : Plan := ⟨agrees,fun _ => True⟩
def openAccount (p : Plan) := track p honest (fun _ => True)

theorem facts :
    agrees honest ∧ ¬ agrees refuse ∧
    draw unguarded honest True ∧ draw unguarded refuse True ∧
    draw principled honest True ∧ ¬ draw principled refuse True := by
  simp [agrees,refuse,honest,draw,unguarded,principled]

theorem surviving (p : Plan) (h : draw p honest True) (v : Version) :
    ¬ fails v (openAccount p) := by
  unfold openAccount track
  rw [verdict]
  exact fun k => k.2 h

theorem inherited :
    (¬ fails purpose (openAccount unguarded) ∧ ¬ fails purpose (openAccount principled)) ∧
    (¬ fails comparison (openAccount unguarded) ∧ ¬ fails comparison (openAccount principled)) :=
  ⟨⟨surviving _ facts.2.2.1 _,surviving _ facts.2.2.2.2.1 _⟩,
    ⟨surviving _ facts.2.2.1 _,surviving _ facts.2.2.2.2.1 _⟩⟩

def veto (p : Plan) := ∀ x, p.principle x → agrees x
def merely (p : Plan) (x : Occasion) (access : Prop) := draw p x access ∧ ¬ veto p

theorem revised :
    merely unguarded honest True ∧ ¬ merely principled honest True :=
  ⟨⟨facts.2.2.1,fun h => facts.2.1 (h refuse trivial)⟩,
    fun h => h.2 (fun _ u => u)⟩

theorem known (p : Plan) (x : Occasion) (a : Prop)
    (d : draw p x a) (defect : ¬ agrees x) : merely p x a :=
  ⟨d,fun k => defect (k x d.2.1)⟩

-- The borrower treats every refusal as prudentially decisive.
def cautious : Plan := ⟨fun _ => True,agrees⟩
def transactions (p : Plan) := fun x a => draw p x a

theorem indistinguishable :
    transactions cautious = transactions principled ∧
    merely cautious honest True ∧ ¬ merely principled honest True := by
  refine ⟨?_,⟨⟨trivial,trivial,facts.1⟩,fun h => facts.2.1 (h refuse trivial)⟩,revised.2⟩
  funext x a
  simp [transactions,draw,cautious,principled]

theorem no_behavior :
    ¬ ∃ d : (Occasion → Prop → Prop) → Prop,
      ∀ p, d (transactions p) ↔ merely p honest True := by
  rintro ⟨d,h⟩
  obtain ⟨e,t,n⟩ := indistinguishable
  have a := (h cautious).mpr t
  rw [e] at a
  exact n ((h _).mp a)

def nominal : Plan := ⟨fun x => x.signed = true,fun _ => True⟩
def hidden := {honest with knows := false}
def opportunity (d : Bool) (lawful : Bool) :=
  credit d (if lawful then .law else .before)

theorem old_test (d : Bool) : track nominal hidden (opportunity d) = test d := by
  simp [track,draw,nominal,hidden,honest,opportunity,test]

theorem original (v : Version) :
    (∀ d, merely nominal hidden (opportunity d false)) ∧
    fails v (track nominal hidden (opportunity false)) ∧
    ¬ fails v (track nominal hidden (opportunity true)) ∧
    ¬ merely nominal hidden (opportunity false true) := by
  rw [old_test,old_test]
  refine ⟨?_,public_result _,(dissenter _).2.2.2.2.2,?_⟩
  · intro d
    exact known _ _ _ ⟨baseline.2.2.1 d,rfl,trivial⟩
      (by simp [agrees,hidden])
  intro k
  have f := public_result purpose
  unfold test at f
  rw [verdict] at f
  exact f.2 k.1.1

-- Index occasions by the proposed draw. The lender may also approve
-- a general practice independently of authorizing one of its uses.
structure Mandate where
  policy : Bool
  occasion : Bool → Occasion

def umbrella (m : Mandate) : Plan :=
  ⟨fun _ => m.policy = true ∧ ∃ i, agrees (m.occasion i),fun _ => True⟩
def selected (p : Mandate → Plan) (m : Mandate) (i : Bool) :=
  merely (p m) (m.occasion i) True
def record : Mandate := ⟨true,fun b => if b then refuse else honest⟩

theorem uses :
    agrees (record.occasion false) ∧ ¬ agrees (record.occasion true) ∧
    draw (umbrella record) (record.occasion true) True ∧
    selected umbrella record true ∧
    ¬ draw principled (record.occasion true) True ∧
    draw principled (record.occasion false) True ∧
    ¬ selected (fun _ => principled) record false := by
  have p : draw (umbrella record) (record.occasion true) True :=
    ⟨trivial,⟨rfl,false,facts.1⟩,trivial⟩
  exact ⟨facts.1,facts.2.1,p,known _ _ _ p facts.2.1,
    facts.2.2.2.2.2,facts.2.2.2.2.1,revised.2⟩

theorem designated (m : Mandate) (i : Bool) (k : m.occasion i = hidden)
    (d : Bool) :
    track nominal (m.occasion i) (opportunity d) = test d ∧
    merely nominal (m.occasion i) (opportunity d false) ∧
    ¬ draw principled (m.occasion i) (opportunity d false) := by
  rw [k]
  exact ⟨old_test d,(original purpose).1 d,fun t => Bool.false_ne_true t.2.1.2.1⟩
end Revision

end Philosophy.Arguments.FalsePromising
end
