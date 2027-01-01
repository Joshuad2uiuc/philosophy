module

public import Philosophy.Arguments.Recognition.Readings
public import Philosophy.Arguments.Recognition.Comparison

/-!
# Hegel — Lordship and bondage

Authority to ask for an account can support contractual standing only with a common outward
stipulation in the cases tested.
-/

@[expose] public section
namespace Philosophy.Arguments.Recognition

namespace Revision
open Comparison

open Reading Term
structure Offer where
  lot : Nat
  price : Nat
  deriving DecidableEq
structure Deal where
  agents : Arrangement
  buyer : Option Offer
  seller : Option Offer
  starts : Bool
  wants : Bool
def ask : Offer := ⟨3,40⟩
def sale : Deal := ⟨commission,some ask,some ask,false,true⟩
def promise : Deal := {sale with seller := none}

theorem inherited :
    (status partnership sale.agents pay = true ∧ status partnership promise.agents pay = true) ∧
    (accountableTo sale.agents pay false = true ∧ accountableTo promise.agents pay false = true) :=
  ⟨⟨(success _).1,(success _).1⟩,⟨(demand false).1,(demand false).1⟩⟩

theorem blind {X : Type} (f : Arrangement → Bool → X) :
    f sale.agents sale.starts = f promise.agents promise.starts := rfl

def agreed (d : Deal) (t : Offer) := d.buyer = some t ∧ d.seller = some t
def binds (d : Deal) (t : Offer) := accountableTo d.agents pay false = true ∧ agreed d t
def begins (d : Deal) (t : Offer) := binds d t ∧ d.starts = true

theorem distinction :
    binds sale ask ∧ ¬binds promise ask ∧ ¬begins sale ask ∧ ¬begins promise ask := by
  simp [binds,begins,agreed,sale,promise,(demand false).1]

theorem shared (d : Deal) (t : Offer) (h : agreed d t) :
    binds d t ↔ status accountable d.agents pay = true := by
  rw [binds,(independent _ _ _).1]
  exact and_iff_left h

theorem original (a : Arrangement) (t : Term) (paid : Bool) :
    accountableTo a t paid = status accountable a t ∧
    (∀ x q, ∃ r, permitted a t x q paid r = true) := independent a t paid

theorem pressure (d : Deal) (w s : Bool) :
    (∀ t, binds {d with starts := s,wants := w} t ↔ binds d t) ∧
    (¬∃ t, binds {sale with seller := some ⟨3,41⟩} t) ∧
    binds {sale with wants := false} ask ∧ begins {sale with starts := true} ask := by
  refine ⟨fun _ => Iff.rfl,?_,distinction.1,distinction.1,rfl⟩
  rintro ⟨t,_,e,h⟩
  have q : ask = (⟨3,41⟩ : Offer) := Option.some.inj (Eq.trans e (Eq.symm h))
  contradiction

theorem return_case (a : Arrangement) (t : Offer) (w s paid : Bool) :
    binds ⟨a,some t,some t,s,w⟩ t ↔ accountableTo a pay paid = true := by
  rw [shared _ _ ⟨rfl,rfl⟩,(original _ _ _).1]

end Revision

end Philosophy.Arguments.Recognition
end
