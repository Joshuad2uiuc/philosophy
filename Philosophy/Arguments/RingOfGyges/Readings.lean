module

public import Philosophy.Arguments.RingOfGyges.Reconstruction

/-!
# Plato — The Ring of Gyges

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.RingOfGyges

/-!
## Alternative premises

How much must inner order outweigh capped public gains?
-/

namespace Alternatives
open Reconstruction
variable {A : Type} (s : Soul) (c : A → List Episode) (p k : Nat)
def ranks (f : A → Nat) (x y : A) := worth s (c y) p (f y) < worth s (c x) p (f x)

theorem possible (x : A) :
    (∃ f : A → Nat, (∀ z, f z ≤ k) ∧ Best (ranks s c p f) x) ↔
     ∀ y, p * reserve (after s (c y)) ≤ p * reserve (after s (c x)) + k := by
  classical
  constructor
  · rintro ⟨f,b,h⟩ y
    have n := h y
    have u := b x
    unfold ranks worth at n
    omega
  · intro bound
    refine ⟨fun y => if y = x then k else 0,fun z => ?_,?_⟩
    · by_cases hz : z = x <;> simp [hz]
    · intro y
      unfold ranks worth
      by_cases e : y = x
      · simp [e]
      · simpa [e] using Nat.not_lt.mpr (bound y)

theorem justice (just : A → Prop) :
    (∀ f : A → Nat, (∀ z, f z ≤ k) → ∀ x, Best (ranks s c p f) x → just x) ↔
    ∀ x, ¬ just x → ∃ y, p * reserve (after s (c x)) + k < p * reserve (after s (c y)) := by
  constructor
  · intro all x bad
    apply Classical.byContradiction
    intro no
    obtain ⟨f,h,m⟩ := (possible s c p k x).mpr (fun y => Nat.le_of_not_gt (fun e => no ⟨y,e⟩))
    exact bad (all f h x m)
  · intro rival f h x top
    apply Classical.byContradiction
    intro bad
    obtain ⟨y,better⟩ := rival x bad
    exact Nat.not_lt.mpr ((possible s c p k x).mp ⟨f,h,top⟩ y) better

theorem priority (high : k < p) (f : A → Nat) (cap : ∀ z, f z ≤ k) (x y : A) :
    ranks s c p f x y ↔ prefers s c f x y := by
  have margin (a b : Nat) (h : a < b) : p*a+k < p*b := by
    have step := Nat.mul_le_mul_left p h
    change p * (a+1) ≤ p*b at step
    rw [Nat.mul_add,Nat.mul_one] at step
    omega
  unfold ranks worth prefers
  have x' := cap x
  have y' := cap y
  rcases Nat.lt_trichotomy (reserve (after s (c x))) (reserve (after s (c y))) with a | e | b
  · have := margin _ _ a
    omega
  · rw [e]
    omega
  · have := margin _ _ b
    omega

theorem equality_case :
    Best (ranks keeper takeOnce 2 (fun b => if b then 6 else 0)) true ∧
    Best (ranks keeper takeOnce 2 (fun b => if b then 6 else 0)) false := by
  constructor <;> intro b <;> cases b <;> unfold ranks <;> decide

def fulfill (act : Bool) := act = true
theorem omission (price : Nat) :
    Best (ranks keeper neutral price (fun _ => 0)) false ∧ ¬ fulfill false := by
  refine ⟨?_,Bool.false_ne_true⟩
  intro b
  cases b <;> exact Nat.lt_irrefl _
end Alternatives

/-!
## Boundary case

If fear of worse rule gets someone to serve, will the philosopher whose turn it is accept a
second call?
-/

namespace Boundary
open Reconstruction

-- True names Ada, false Ben. Earlier completed shifts occur in order.
structure Call where
  educated : Bool
  accepted : Bool
  past : List Bool
  adaCalled : Bool
  benAvailable : Bool
  law : Bool
  wants : Bool

def owes (c : Call) : Prop := c.educated ∧ true ∉ c.past
def debtDue (c : Call) : Prop := owes c ∧ c.adaCalled
def bare (c : Call) : Prop := (c.educated ∨ c.accepted) ∧ c.adaCalled

def ordinary (h : List Bool) : Call := ⟨true,false,h,true,true,true,true⟩

theorem second :
    ¬debtDue (ordinary [true,false]) ∧ bare (ordinary [true,false]) ∧
    ¬debtDue (ordinary [true]) ∧ bare (ordinary [true]) := by
  simp [debtDue, owes, bare, ordinary]

-- In choices true is refusal. Reuse the original ordering, assigning
-- the eight units of advantage to extra time for study.
def complies (duty : Prop) (decline : Bool) : Prop := duty → decline = false

theorem original_failure (duty : Prop) (required : duty) :
    Best (prefers keeper neutral prize) true ∧ ¬complies duty true :=
  ⟨missing_link.1, fun h => Bool.noConfusion (h required)⟩

-- Compare equal workloads only among the available, equally qualified pair.
def rotation (c : Call) : Prop :=
  c.adaCalled ∧ (c.benAvailable → c.past.count true ≤ c.past.count false)
def statute (c : Call) : Prop :=
  rotation c ∧ c.law ∧ (c.educated ∨ c.accepted)
def request (debt : Call → Prop) (c : Call) : Prop :=
  rotation c ∧ c.wants ∧ debt c
def continuing (c : Call) : Prop := c.educated

theorem fair_turn :
    statute (ordinary [true,false]) ∧ ¬statute (ordinary [true]) ∧
    statute {ordinary [true] with benAvailable := false} ∧
    ¬statute {ordinary [true,false] with adaCalled := false} := by
  simp [statute, rotation, ordinary]

theorem volunteer :
    let c := {ordinary [] with educated := false}
    ¬statute c ∧ statute {c with accepted := true} ∧
    ¬request continuing {c with accepted := true} ∧
    ¬debtDue {c with accepted := true} := by
  simp [statute, rotation, ordinary, request, continuing, debtDue, owes]

-- Cross the two changes independently. An invitation precedes enactment.
theorem invitation :
    let first := {ordinary [] with law := false}
    let later := {ordinary [true,false] with law := false}
    request owes first ∧ ¬statute first ∧
    ¬request owes later ∧ request continuing later ∧ ¬statute later ∧
    ¬request continuing {later with wants := false} := by
  simp [statute, rotation, ordinary, request, continuing, owes]

theorem agreement (c : Call) (educated : c.educated) (signal : c.law ↔ c.wants) :
    statute c ↔ request continuing c := by
  simp [statute, request, continuing, educated, signal]

-- A worse government costs both residents p units of external advantage.
-- Serving or having an equally able willing substitute avoids that cost.
-- Give both options a baseline of p, avoiding truncation even when p > g.
def goods (backup : Bool) (g p : Nat) (skip : Bool) : Nat :=
  (if skip then g else 0) + (if skip && !backup then 0 else p)

theorem refusal (b : Bool) (g p : Nat) :
    Best (prefers keeper neutral (goods b g p)) true ↔ b ∨ p ≤ g := by
  cases b <;> simp [Best, prefers, neutral, goods, Bool.forall_bool, reserve,
    after, step, keeper]

theorem service (b : Bool) (g p : Nat) (gain : 0 < g) :
    Best (prefers keeper neutral (goods b g p)) false ↔ ¬b ∧ g ≤ p := by
  cases b <;> simp [Best, prefers, neutral, goods, Bool.forall_bool, reserve,
    after, step, keeper] <;> omega

-- In the paired choice the substitute is available and only willingness
-- remains open. For each unilateral comparison hold the other's offer fixed.
def stable (g p : Nat) (a b : Bool) : Prop :=
  Best (prefers keeper neutral (goods (!b) g p)) a ∧
  Best (prefers keeper neutral (goods (!a) g p)) b

theorem stable_iff (g p : Nat) (gain : 0 < g) (fear : g < p) (a b : Bool) :
    stable g p a b ↔ a ≠ b := by
  cases a <;> cases b <;> simp [stable, refusal, service _ _ _ gain] <;> omega

theorem same_city (g p : Nat) (gain : 0 < g) (fear : g < p) :
    let c := ordinary [true,false]
    stable g p false true ∧ complies (statute c) false ∧
    stable g p true false ∧ ¬complies (statute c) true ∧
    ¬complies (request continuing c) true := by
  have due := fair_turn.1
  have asked := (agreement (ordinary [true,false]) rfl Iff.rfl).mp due
  simp [stable_iff g p gain fear, complies, due, asked]

theorem threshold :
    stable 4 4 true true ∧ stable 4 4 false true ∧
    stable 5 4 true true ∧ ¬stable 5 4 false true := by
  simp [stable, refusal, service _ 4 _ (by decide), service _ 5 _ (by decide)]

-- Restore the original universal quantification over external rewards.
-- Vary the psychic course of declining while service is neutral.
def course (decline : List Episode) (skip : Bool) := if skip then decline else []

theorem every_fortune (duty : Prop) (required : duty) (decline : List Episode) :
    (∀ f a, Best (prefers keeper (course decline) f) a → complies duty a) ↔
    0 < load keeper decline := by
  rw [reply_iff keeper (course decline) (complies duty) ⟨false, rfl⟩]
  have healthy : Governs keeper 0 := by unfold Governs; decide
  simp [complies, required, course, healthy]

theorem unseen :
    let due := statute (ordinary [true,false])
    (∀ f a, Best (prefers keeper (course [raid]) f) a → complies due a) ∧
    ¬(∀ f a, Best (prefers keeper (course [⟨0,0⟩]) f) a → complies due a) := by
  change (∀ f a, _ → _) ∧ ¬(∀ f a, _ → _)
  rw [every_fortune _ fair_turn.1, every_fortune _ fair_turn.1]
  decide

-- Let an off-duty equal observe the vacancy and respond. This tests
-- whether the simultaneous result was an artifact of fixed expectations.
def follows (g p : Nat) (reply : Bool → Bool) : Prop :=
  ∀ a, Best (prefers keeper neutral (goods (!a) g p)) (reply a)

def firstMoves (g p : Nat) (reply : Bool → Bool) (a : Bool) : Prop :=
  Best (prefers keeper neutral (fun x => goods (!(reply x)) g p x)) a

theorem backup_plan (g p : Nat) (gain : 0 < g) (fear : g < p) (reply : Bool → Bool) :
    follows g p reply ↔ (reply false = true ∧ reply true = false) := by
  unfold follows
  rw [Bool.forall_bool]
  cases h : reply false <;> cases k : reply true <;>
    simp [refusal, service _ _ _ gain] <;> omega

theorem first_refuses (g p : Nat) (gain : 0 < g) (fear : g < p)
    (reply : Bool → Bool) (optimal : follows g p reply) (a : Bool) :
    firstMoves g p reply a ↔ a = true := by
  obtain ⟨onDuty, offDuty⟩ := (backup_plan g p gain fear reply).mp optimal
  cases a <;> simp [firstMoves, Best, Bool.forall_bool, onDuty, offDuty, prefers,
    goods, neutral, after, step, keeper, reserve] <;> omega

theorem observed_vacancy :
    follows 1 2 Bool.not ∧ firstMoves 1 2 Bool.not true ∧
    ¬firstMoves 1 2 Bool.not false ∧ ¬complies (statute (ordinary [true,false])) true := by
  have follow := (backup_plan 1 2 (by decide) (by decide) Bool.not).mpr ⟨rfl, rfl⟩
  simp [follow, first_refuses 1 2 (by decide) (by decide) _ follow, complies, fair_turn.1]

end Boundary

/-!
## Related arguments

Can the same account of self-command explain why correction helps an invisible thief, why it
would be better never to have stolen, and which acts of withholding gold count as theft?
-/

namespace Exchange
open Reconstruction

structure Treatment where
  tame : Nat
  rally : Nat

-- Correct only the changes made on this occasion.
def net (s : Soul) (e : Episode) (c : Treatment) : Episode :=
  ⟨e.feed - c.tame, min s.ally e.turn - c.rally⟩
def restore (s : Soul) (e : Episode) (c : Treatment) : Soul :=
  let bad := step s e
  let recovered := min (min s.ally e.turn) c.rally
  ⟨bad.reason,bad.ally + recovered,bad.rival - recovered,bad.wild - min e.feed c.tame⟩

theorem corrected (s : Soul) (e : Episode) (c : Treatment) :
    restore s e c = after s [net s e c] ∧
    load s [net s e c] ≤ load s [e] ∧
    (load s [net s e c] = 0 ↔ e.feed ≤ c.tame ∧ min s.ally e.turn ≤ c.rally) := by
  simp [restore,after,net,step,load]
  omega

theorem cure (s : Soul) (e : Episode) (c : Treatment) :
    (reserve (after s [e]) < reserve (restore s e c) ↔
      load s [net s e c] < load s [e] ∧ load s [net s e c] < reserve s) ∧
    reserve (restore s e c) ≤ reserve s := by
  rw [(corrected s e c).1,remaining,remaining]
  omega

inductive Course where | abstain | amend | hide deriving DecidableEq
open Course

def act (e : Episode) (x : Course) := if x = abstain then [] else [e]
def finalState (s : Soul) (e : Episode) (c : Treatment) : Course → List Episode
  | abstain => []
  | amend => [net s e c]
  | hide => [e]
def fair (x : Course) := x = abstain

theorem endpoint (s : Soul) (e : Episode) (c : Treatment) :
    (∀ fortune x, Best (prefers s (finalState s e c) fortune) x → fair x) ↔
    Governs s 0 ∧ 0 < load s [net s e c] := by
  rw [reply_iff _ _ _ ⟨abstain,by simp [finalState,load]⟩]
  constructor
  · exact fun h => h amend (by unfold fair; decide)
  · rintro ⟨g,p⟩ x u
    cases x with
    | abstain => exact (u rfl).elim
    | amend => exact ⟨g,p⟩
    | hide => exact ⟨g,Nat.lt_of_lt_of_le p (corrected s e c).2.1⟩

def health (s : Soul) (e : Episode) (c : Treatment) (w : Nat) (x : Course) :=
  w * reserve (after s (act e x)) + reserve (after s (finalState s e c x))

def prefer (H F : Course → Nat) (x y : Course) :=
  H y < H x ∨ (H y = H x ∧ F y < F x)

def order (H : Course → Nat) :=
  ∀ F, prefer H F abstain amend ∧ prefer H F amend hide

theorem strict (H : Course → Nat) :
    order H ↔ H amend < H abstain ∧ H hide < H amend := by
  constructor
  · intro h
    simpa [prefer] using h (fun _ => 0)
  · exact fun h _ => ⟨.inl h.1,.inl h.2⟩

theorem zero (s : Soul) (e : Episode) (c : Treatment) :
    prefer (health s e c 0) = prefers s (finalState s e c) := by
  funext f x y
  simp [prefer,health,prefers]

theorem stages (s : Soul) (e : Episode) (c : Treatment) (w : Nat) :
    order (health s e c w) ↔
    (load s [net s e c] < load s [e] ∧ load s [net s e c] < reserve s) ∧
    (0 < w ∨ 0 < load s [net s e c]) := by
  rw [strict]
  simp only [health,act,finalState,
    show amend ≠ abstain by decide,show hide ≠ abstain by decide,↓reduceIte]
  rw [show after s [] = s from rfl,remaining,remaining]
  have m := Nat.mul_le_mul_left w (Nat.sub_le (reserve s) (load s [e]))
  constructor
  · intro h
    by_cases g : w = 0
    · subst w; simp at h; omega
    · omega
  · rintro ⟨h,k|k⟩
    · have d : reserve s - load s [e] < reserve s := by omega
      have z := Nat.mul_lt_mul_of_pos_left d k
      omega
    · omega

theorem sufficient (H : Course → Nat) (good : order H) :
    ∀ F x, Best (prefer H F) x → fair x := by
  have k := (strict H).mp good
  intro F x b
  cases x
  · rfl
  · exact (b abstain (.inl k.1)).elim
  · exact (b amend (.inl k.2)).elim

theorem return_to_ring (s : Soul) (e : Episode) (c : Treatment) (w : Nat) (p : 0 < w) :
    (∀ F x, Best (prefer (health s e c w) F) x → fair x) ↔
    Governs s 0 ∧ 0 < load s [e] := by
  have lo := (corrected s e c).2.1
  let H := health s e c w
  have le : H amend ≤ H abstain := by
    have m := Nat.mul_le_mul_left w (Nat.sub_le (reserve s) (load s [e]))
    simp [H,health,act,finalState,remaining,show load s [] = 0 by simp [load]]
    omega
  have le' : H hide ≤ H amend := by
    simp [H,health,act,finalState,remaining]
    omega
  rw [test_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro u
    have eq : reserve s - load s [e] = reserve s := by omega
    have same : H hide = H abstain := by simp [H,health,act,finalState,remaining,show load s [] = 0 by simp [load],eq]
    have b : Best (prefer H (fun _ => 0)) hide := by
      intro y
      cases y <;> simp [prefer] <;> omega
    exact (by decide : hide ≠ abstain) (h _ _ b)
  · rintro ⟨g,k⟩ F x b
    have l : H amend < H abstain := by
      have d : reserve s - load s [e] < reserve s := by omega
      have z := Nat.mul_lt_mul_of_pos_left d p
      simp [H,health,act,finalState,remaining,show load s [] = 0 by simp [load]]
      omega
    cases x
    · rfl
    · exact (b abstain (.inl l)).elim
    · exact (b abstain (.inl (Nat.lt_of_le_of_lt le' l))).elim

def bribe (x : Course) := if x = amend then 8 else 0

theorem examples :
    order (health keeper raid ⟨1,0⟩ 0) ∧
    ¬order (health keeper raid ⟨1,1⟩ 0) ∧
    Best (prefer (health keeper raid ⟨1,1⟩ 0) bribe) amend ∧
    order (health keeper raid ⟨1,1⟩ 1) ∧
    ¬order (health keeper raid ⟨0,0⟩ 1) ∧
    (∀ F x, Best (prefer (health keeper raid ⟨0,0⟩ 1) F) x → fair x) := by
  simp only [stages,return_to_ring _ _ _ 1 (by decide)]
  refine ⟨by decide,by decide,?_,by decide,by decide,?_⟩
  · intro y
    cases y <;> unfold prefer <;> decide
  · unfold Governs; decide

theorem sanction (F : Course → Nat) :
    let P := prefer (health keeper raid ⟨1,1⟩ 0) F
    P amend hide ∧ (P abstain amend ↔ F amend < F abstain) ∧
    (Best P amend ↔ F abstain ≤ F amend) ∧
    (Best P abstain ↔ F amend ≤ F abstain) := by
  intro P
  have u : P amend hide := .inl (by decide)
  have a : P abstain amend ↔ F amend < F abstain := by
    change (5 < 5 ∨ (5 = 5 ∧ _)) ↔ _
    simp
  have b : P amend abstain ↔ F abstain < F amend := by
    change (5 < 5 ∨ (5 = 5 ∧ _)) ↔ _
    simp
  have ir : ∀ x, ¬P x x := fun x => by simp [P,prefer]
  have bad : ¬P hide abstain ∧ ¬P hide amend := by
    change ¬(5 < 2 ∨ (5 = 2 ∧ _)) ∧ ¬(5 < 2 ∨ (5 = 2 ∧ _))
    simp
  refine ⟨u,a,⟨fun k => Nat.le_of_not_lt (fun h => k _ (a.mpr h)),?_⟩,
    ⟨fun k => Nat.le_of_not_lt (fun h => k _ (b.mpr h)),?_⟩⟩
  · intro k y
    cases y
    · rw [a]; omega
    · exact ir _
    · exact bad.2
  · intro k y
    cases y
    · exact ir _
    · rw [b]; omega
    · exact bad.1

theorem floor :
    let e : Episode := ⟨6,0⟩
    let c : Treatment := ⟨1,0⟩
    load keeper [net keeper e c] < load keeper [e] ∧
    reserve (restore keeper e c) = 0 ∧
    ¬order (health keeper e c 1) ∧ order (health keeper e ⟨2,0⟩ 1) := by
  simp only [stages]
  decide

inductive Gold where | repay | hold | steal deriving DecidableEq
open Gold
def delivered (x : Gold) := decide (x = repay)
def safe (risk : Bool) (x : Gold) := !(risk && delivered x)
def due (risk : Bool) (x : Gold) := delivered x = !risk ∧ x ≠ steal
def gain (x : Gold) : Nat := if x = steal then 8 else 0

theorem deposit :
    due false repay ∧ ¬due true repay ∧ due true hold ∧ ¬due false hold ∧
    ¬due true steal ∧ safe true steal = true ∧ gain hold = 0 ∧
    ¬ (∃ label : Bool → Bool → Bool → Prop, ∀ r x,
        label r (delivered x) (safe r x) ↔ due r x) := by
  refine ⟨by simp [due,delivered],by simp [due,delivered],by simp [due,delivered],
    by simp [due,delivered],by simp [due],rfl,rfl,?_⟩
  rintro ⟨l,h⟩
  have a := (h true hold).mpr (by simp [due,delivered])
  exact ((h true steal).mp a).2 rfl

def history (harm delay greed : List Episode) (risk : Bool) : Gold → List Episode
  | repay => if risk then harm else []
  | hold => if risk then [] else delay
  | steal => greed

theorem safeguards (h d g : List Episode) :
    (∀ r F x, Best (prefers keeper (history h d g r) F) x → due r x) ↔
    0 < load keeper h ∧ 0 < load keeper d ∧ 0 < load keeper g := by
  have base : ∀ r, ∃ x, load keeper (history h d g r x) = 0 := by
    intro r
    cases r
    · exact ⟨repay,by simp [history,load]⟩
    · exact ⟨hold,by simp [history,load]⟩
  simp only [reply_iff keeper _ _ (base _)]
  constructor
  · intro a
    exact ⟨(a true repay (by simp [due,delivered])).2,
      (a false hold (by simp [due,delivered])).2,(a true steal (by simp [due])).2⟩
  · rintro ⟨a,b,c⟩ r x j
    refine ⟨(by unfold Governs; decide),?_⟩
    cases r <;> cases x <;> simp_all [history,due,delivered]

theorem prudent :
    Best (prefers keeper (history [raid] [raid] [] true) gain) steal ∧
    safe true steal = safe true hold ∧
    reserve (after keeper (history [raid] [raid] [] true steal)) =
      reserve (after keeper (history [raid] [raid] [] true hold)) ∧
    (∀ r F x, Best (prefers keeper (history [raid] [raid] [raid] r) F) x → due r x) := by
  refine ⟨?_,rfl,rfl,(safeguards _ _ _).mpr (by decide)⟩
  intro x
  cases x <;> unfold prefers <;> decide

def noResidual (s : Soul) (e : Episode) (c : Treatment) (x : Course) :=
  load s (finalState s e c x) = 0

theorem final_condition (s : Soul) (e : Episode) (c : Treatment) (start : Governs s 0) :
    (∀ F x, Best (prefers s (finalState s e c) F) x → noResidual s e c x) ∧
    (noResidual s e c amend ↔ e.feed ≤ c.tame ∧ min s.ally e.turn ≤ c.rally) ∧
    ¬fair amend := by
  refine ⟨?_,(corrected s e c).2.2,by unfold fair; decide⟩
  rw [reply_iff _ _ _ ⟨abstain,by simp [finalState,load]⟩]
  exact fun x wrong => ⟨start,Nat.pos_of_ne_zero wrong⟩

theorem incurable (s : Soul) (e : Episode) (c : Treatment)
    (noBenefit : reserve (restore s e c) ≤ reserve (after s [e])) :
    (∀ w, ¬order (health s e c w)) ∧
    (∀ w F, prefer (health s e c w) F amend hide ↔ F hide < F amend) := by
  have eq : reserve (after s [net s e c]) = reserve (after s [e]) := by
    rw [(corrected s e c).1,remaining,remaining] at noBenefit
    have lo := (corrected s e c).2.1
    rw [remaining,remaining]
    omega
  constructor
  · intro w h
    exact Nat.not_lt_of_le noBenefit ((cure s e c).1.mpr ((stages _ _ _ _).mp h).1)
  · intro w F
    simp [prefer,health,act,finalState,eq]
end Exchange

end Philosophy.Arguments.RingOfGyges
end
