module

public import Philosophy.Arguments.Preemption.Readings
public import Philosophy.Arguments.Preemption.Comparison

/-!
# Lewis — Counterfactual causation and preemption

Admit a separate comparison for a backup hit that responds to interrupting the first hit. This
is an additional hypothesis about permitted interventions.
-/

@[expose] public section
namespace Philosophy.Arguments.Preemption

namespace Revision
open Comparison

open Comparison.Fork Comparison.Reading
-- Both throws occur. The indicated start is the one under test.
inductive Throw | suzy | billy deriving DecidableEq
open Throw

def firstRock (x : Throw) (on : Bool) := if x = suzy then on else true
def secondRock (x : Throw) (on : Bool) := if x = billy then on else true
def later (b d : Bool) := b && !d
def breaks (b d : Bool) := d || later b d

-- The old comparison without a separately held hit substitutes the
-- second hit equation into the outcome. For Billy the first hit is fixed.
def ordinary (x : Throw) := match x with
  | suzy => rescue
  | billy => ⟨fun _ => true,fun _ _ => false,fun c d _ => breaks c d,false,false⟩

theorem projection (x : Throw) (on : Bool) :
    (ordinary x).regular on = breaks (secondRock x on) (firstRock x on) ∧
    (ordinary x).response on = firstRock x on ∧
    (ordinary x).givenResponse false = breaks true false := by
  cases x <;> cases on <;> decide

theorem second_no (r : Reading) : ¬credit r (ordinary billy) := by
  cases r <;> simp [credit,ancestor,viaResponse,viaSide,responseLink,sideLink,regular,active,
    keepResponse,ordinary,breaks,later]

theorem inherited :
    (¬ credit supported (ordinary suzy) ∧ ¬ credit supported (ordinary billy)) ∧
    (¬ credit ancestry (ordinary suzy) ∧ ¬ credit ancestry (ordinary billy)) :=
  ⟨⟨late _,second_no _⟩,late _,second_no _⟩

theorem order :
    (ordinary suzy).givenResponse false = true ∧
    (race true false).givenResponse false = false ∧
    (∀ c, (ordinary suzy).regular c = (race true false).regular c) ∧
    (∀ c, (ordinary suzy).response c = (race true false).response c) := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> intro c <;> cases c <;> rfl

structure Locks where
  other : Bool
  firstHit : Bool
  secondHit : Bool
  result : Bool

def held (lock actual natural : Bool) := if lock then actual else natural

def model (named : Bool) (x : Throw) (on : Bool) (k : Locks) :=
  let a := if x = suzy then on else held k.other true true
  let b := if x = billy then on else held k.other true true
  let d := held k.firstHit true a
  let s := held (named && k.secondHit) false (later b d)
  held k.result true (d || s)

def modification (named : Bool) (x : Throw) :=
  ∃ k, model named x true k = true ∧ model named x false k = false

theorem table (named : Bool) (x : Throw) (k : Locks) :
    model named x true k = true ∧
    (model named x false k = false ↔
      x = suzy ∧ k.firstHit = false ∧ named = true ∧ k.secondHit = true ∧ k.result = false) := by
  rcases k with ⟨a,b,c,d⟩
  cases x <;> cases named <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sensitivity (named : Bool) (x : Throw) :
    modification named x ↔ x = suzy ∧ named = true := by
  constructor
  · rintro ⟨k,_,h⟩
    obtain ⟨a,_,b,_⟩ := (table _ _ k).2.mp h
    exact ⟨a,b⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨⟨false,false,true,false⟩,rfl,rfl⟩

theorem revised :
    modification true suzy ∧ ¬ modification true billy ∧
    ¬ modification false suzy ∧ ¬ modification false billy := by
  simp [sensitivity]

theorem coarse (x : Throw) :
    modification false x ↔ credit supported (ordinary x) := by
  cases x
  · exact iff_of_false revised.2.2.1 inherited.1.1
  exact iff_of_false revised.2.2.2 inherited.1.2

-- Actual-value holds in an old fork with no dependence of the side
-- on the middle. Fixing the outcome at its actual true value cannot help.
def candidate (f : Fork) (a b : Bool) :=
  f.finish false (held a (f.response true) (f.response false))
    (held (b && f.named) (f.side true false) (f.side false false))

def intervene (f : Fork) :=
  f.regular true = true ∧ ∃ a b, candidate f a b = false

theorem options (f : Fork) :
    intervene f ↔ credit represented f ∨
      (f.regular true = true ∧ f.named = true ∧
        f.finish false (f.response true) (f.side true false) = false) := by
  cases e : f.named <;>
    simp [intervene,credit,active,regular,keepResponse,keepSide,candidate,held,e,Bool.exists_bool] <;>
    grind

theorem racing (h : Bool) :
    intervene (race true h) ∧ (credit supported (race true h) ↔ h = true) := by
  refine ⟨(options _).mpr (.inl ((rival _ h).mpr (.inl (by intro e; cases e)))),?_⟩
  simp [rival]

theorem boulder (n d : Bool) :
    (intervene (hiker n d) ↔ n = true) ∧
    (credit supported (hiker n d) ↔ n = true ∧ d = true) := by
  rw [options,rock,rock]
  simp [hiker]

theorem original :
    intervene (race true true) ∧ ¬ intervene blocked ∧ intervene (race false false) ∧
    ¬ intervene rescue ∧ ¬ intervene (hiker false false) ∧
    intervene (hiker true false) ∧ intervene (hiker true true) ∧
    ¬ credit supported (hiker true false) ∧
    intervene alarm ∧ ¬ credit supported alarm := by
  refine ⟨(racing _).1,?_,(options _).mpr (.inl (direct _)),?_,
    fun h => Bool.false_ne_true ((boulder _ _).1.mp h),(boulder _ _).1.mpr rfl,
    (boulder _ _).1.mpr rfl,fun h => Bool.false_ne_true (((boulder _ _).2.mp h).2),
    (options _).mpr (.inl trigger.2.1),trigger.2.2.1⟩
  · rw [options]
    simp only [inhibited, false_or]
    simp [blocked]
  rw [options]
  simp only [late, false_or]
  simp [rescue]

def redundant : Fork :=
  ⟨id,fun c _ => c,fun c d e => c || !d || !e,true,false⟩

theorem joint_hold :
    intervene redundant ∧ ¬ credit represented redundant ∧
    (∀ a b, candidate redundant a b = false ↔ a = true ∧ b = true) := by
  refine ⟨⟨rfl,true,true,rfl⟩,?_,?_⟩
  · simp [credit,active,redundant,regular,keepResponse,keepSide]
  intro a b
  cases a <;> cases b <;> decide

-- A separate proposal. Keep supported comparisons and add an actual
-- hold only for a side variable that changes under interruption.
def reacts (s : Bool → Bool → Bool) := s true false ≠ s true true
def hybrid (f : Fork) (s : Bool → Bool → Bool) (extra : Prop) :=
  credit supported f ∨ (reacts s ∧ extra)

theorem preserved (f : Fork) :
    hybrid f (fun c _ => f.side c false) (intervene f) ↔ credit supported f :=
  ⟨fun h => h.elim id (fun t => (t.1 rfl).elim),Or.inl⟩

def hits (x : Throw) (on d : Bool) := later (secondRock x on) d
def mixed (x : Throw) := hybrid (ordinary x) (hits x) (modification true x)
theorem downstream :
    mixed suzy ∧ ¬ mixed billy ∧
    intervene (hiker true false) ∧
    ¬ hybrid (hiker true false) (fun c _ => (hiker true false).side c false)
       (intervene (hiker true false)) := by
  have n := original.2.2.2.2.2
  exact ⟨.inr ⟨(by decide : true ≠ false),revised.1⟩,
    fun h => h.elim inherited.1.2 (fun p => revised.2.1 p.2),n.1,
    fun h => n.2.2.1 ((preserved _).mp h)⟩

theorem complement (s : Bool → Bool → Bool) (k a b : Bool) :
    (reacts (fun x y => !s x y) ↔ reacts s) ∧
    (!(held k (!a) (!b))) = held k a b := by
  simp [reacts,held]
  cases k <;> simp

def recode (named : Bool) (x : Throw) (on : Bool) (k : Locks) :=
  let a := if x = suzy then on else held k.other true true
  let b := if x = billy then on else held k.other true true
  let d := held k.firstHit true a
  let miss := held (named && k.secondHit) true (!later b d)
  held k.result true (d || !miss)

theorem invariant (n : Bool) (x : Throw) (on : Bool) (k : Locks) :
    recode n x on k = model n x on k ∧
    (reacts (fun c d => !hits x c d) ↔ reacts (hits x)) := by
  refine ⟨?_,(complement _ false false false).1⟩
  unfold recode model
  cases n <;> cases k with
    | mk c d e f => cases e <;> simp [held]
end Revision

end Philosophy.Arguments.Preemption
end
