module

public import Philosophy.Arguments.Underdetermination.Readings
public import Philosophy.Arguments.Underdetermination.Comparison

/-!
# Duhem and Quine — Underdetermination

State how the controls constrain the live exposure before diagnosing a change in support.
-/

@[expose] public section
namespace Philosophy.Arguments.Underdetermination

namespace Revision
open Comparison
open Reconstruction

def w : Prior := ⟨1,3,1,3⟩
theorem inherited : eliminate (some false) ∧ lower w (some false) :=
  ⟨Comparison.elimination.2.1,(Comparison.control w (by unfold positive w; decide)).1⟩

-- Pre- and post-exposure states as functions of the live wiring
abbrev Coupling := Bool → Bool × Bool
def lock : Coupling := fun b => (b,b)
def restore : Coupling := fun _ => (false,false)
def ok (c : Coupling) (b : Bool) := c b = (false,false)
def fits (c : Coupling) (t r : Bool) :=
  meter.predict t r .signal = false ∧ meter.predict t (c r).1 .zero = false ∧
    meter.predict t (c r).2 .zero = false

theorem compatible (c : Coupling) (t : Bool) :
    (∃ r, fits c t r) ↔ ok c t := by
  unfold fits ok
  cases t <;> simp [meter,Prod.ext_iff]

def counts (p : Prior) (c : Coupling) :=
  (if c true = (false,false) then p.b else 0,if c false = (false,false) then p.c else 0)
def drop (p : Prior) (c : Coupling) :=
  (counts p c).1 * (p.c+p.d) < (counts p c).2 * (p.a+p.b)
def must (p : Prior) (F : Coupling → Prop) :=
  (∃ c, F c) ∧ ∀ c, F c → drop p c

def fixed := fun c => c = lock
def loose := fun c => c = lock ∨ c = restore
theorem cases_test : must w fixed ∧ ¬must w loose ∧
    counts w lock = (0,1) ∧ counts w restore = (3,1) ∧
    (∃ r, fits restore true r) ∧ (∃ r, fits restore false r) := by
  refine ⟨⟨⟨lock,rfl⟩,?_⟩,fun h => ?_,rfl,rfl,(compatible _ _).mpr rfl,(compatible _ _).mpr rfl⟩
  · rintro c rfl
    unfold drop counts lock w
    decide
  · have k := h.2 restore (.inr rfl)
    exact (by unfold drop counts restore w; decide : ¬drop w restore) k

def original (q : Option Bool) : Coupling :=
  fun r => if q = none ∨ q = some r then (false,false) else (true,true)

theorem return_test (p : Prior) (q : Option Bool) :
    (drop p (original q) ↔ lower p q) ∧
    ((¬∃ r, fits (original q) true r) ↔ eliminate q) ∧
    counts p (original q) = support p q := by
  rw [compatible,eliminate,Comparison.which]
  rcases q with _|(_|_) <;> simp [drop,lower,counts,original,support,ok]

-- n normal-only arrangements per m uninformative ones.
def mix (n m : Nat) :=
  (n*(counts w lock).1 + m*(counts w restore).1,
   n*(counts w lock).2 + m*(counts w restore).2)

theorem threshold (n m : Nat) :
    ((mix n m).1 * (w.c+w.d) < (mix n m).2 * (w.a+w.b) ↔ 2*m < n) ∧
    ((mix n m).1 = 0 ↔ m = 0) := by
  simp [mix,counts,w,lock,restore]
  omega

theorem first_only :
    must w (fun c => c = lock ∨ c = (fun b => (b,false))) ∧ ¬must w loose := by
  refine ⟨⟨⟨lock,.inl rfl⟩,?_⟩,cases_test.2.1⟩
  rintro c (rfl|rfl) <;> unfold drop counts w <;> decide

def possible (p : Prior) (c : Coupling) := 0 < (counts p c).1 + (counts p c).2
def licensed (p : Prior) (F : Coupling → Prop) :=
  must p (fun c => F c ∧ possible p c)
def broken : Coupling := fun _ => (true,false)

theorem impossible : (∀ t r, ¬fits broken t r) ∧ ¬possible w broken ∧
    ¬must w (fun c => c = lock ∨ c = broken) ∧
    licensed w (fun c => c = lock ∨ c = broken) ∧
    ¬licensed w (fun c => c = broken) := by
  have n : ¬possible w broken := by unfold possible counts w; decide
  have m : ¬drop w broken := by unfold drop counts w; decide
  refine ⟨fun t r h => Bool.false_ne_true h.2.1.symm,n,fun k => m (k.2 broken (.inr rfl)),
    ⟨⟨lock,.inl rfl,by unfold possible counts w; decide⟩,?_⟩,?_⟩
  · rintro c ⟨(rfl|rfl),h⟩
    · exact cases_test.1.2 lock rfl
    · exact (n h).elim
  · rintro ⟨⟨_,rfl,h⟩,_⟩
    exact n h

theorem conditioning : licensed w fixed ∧ ¬licensed w loose := by
  refine ⟨⟨⟨lock,rfl,by unfold possible counts w; decide⟩,fun _ h => cases_test.1.2 _ h.1⟩,
    fun k => ?_⟩
  have p := k.2 restore ⟨.inr rfl,by unfold possible counts w; decide⟩
  exact (by unfold drop counts w; decide : ¬drop w restore) p

theorem singleton (p : Prior) (q : Option Bool) (pos : positive p) :
    licensed p (fun c => c = original q) ↔ lower p q := by
  have k := return_test p q
  have h : possible p (original q) := by
    unfold possible
    rw [k.2.2]
    exact (Comparison.margins p pos q).2.2
  refine ⟨fun a => k.1.mp (a.2 _ ⟨rfl,h⟩),fun a => ⟨⟨_,rfl,h⟩,?_⟩⟩
  rintro _ ⟨rfl,_⟩
  exact k.1.mpr a

end Revision

end Philosophy.Arguments.Underdetermination
end
