module

public import Philosophy.Arguments.Preemption.Reconstruction

/-!
# Lewis — Counterfactual causation and preemption

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Preemption

/-!
## Alternative premises

Can changing both stones’ timing distinguish the actual winner from its backup?
-/

namespace Alternatives
open Reconstruction

-- Both stones arrive. A break occurs at the earliest arrival.
abbrev time (a b : Nat) := min a b
def affects (lo hi other : Nat) := ∃ i j, lo ≤ i ∧ i < j ∧ j ≤ hi ∧
  time i other ≠ time j other
def tracks (lo hi other : Nat) := ∀ i j, lo ≤ i → i < j → j ≤ hi →
  time i other < time j other

theorem late_control : ¬ Chain (relation true 8) .lead .shatter ∧
    prompt (actual true) ∧
    time 4 9 ≠ time 6 9 := by
  exact ⟨late_failure,(timing_contrast (by decide : 0 < 8)).1,by decide⟩

theorem affects_iff (lo hi other : Nat) :
    affects lo hi other ↔ lo < hi ∧ lo < other := by
  unfold affects time
  constructor
  · rintro ⟨i,j,h₁,h₂,h₃,h₄⟩
    omega
  · intro h
    exact ⟨lo,hi,by omega,by omega,by omega,by omega⟩

theorem tracks_iff {lo hi : Nat} (nontrivial : lo < hi) (other : Nat) :
    tracks lo hi other ↔ hi ≤ other := by
  unfold tracks time
  constructor
  · intro h
    have last := h (hi-1) hi (by omega) (by omega) (by omega)
    omega
  · intro h i j a b c
    omega

theorem neighborhoods (a b radius : Nat) (positive : 0 < radius) (lead : a < b) :
    affects (a-radius) (a+radius) b ∧
    (affects (b-radius) (b+radius) a ↔ b-radius < a) ∧
    (tracks (a-radius) (a+radius) b ↔ a+radius ≤ b) := by
  rw [affects_iff,affects_iff,tracks_iff (by omega : a-radius < a+radius)]
  omega

theorem reversal : tracks 4 6 9 ∧ ¬ affects 8 10 5 ∧
    affects 3 11 5 ∧ ¬ tracks 3 11 5 ∧ time 5 3 = 3 := by
  rw [tracks_iff (by decide : 4 < 6), affects_iff, affects_iff,
    tracks_iff (by decide : 3 < 11)]
  unfold time
  decide

-- Hold throws, lead flight and shattering fixed as the times vary.
def coarse (_a _b : Nat) : History := actual true

theorem coarse_loss : prompt (coarse 4 9) ∧ prompt (coarse 6 9) ∧
    ¬ ∃ read : History → Nat, ∀ a b, a < b → read (coarse a b) = time a b := by
  refine ⟨late_control.2.1,late_control.2.1, ?_⟩
  rintro ⟨read,h⟩
  exact late_control.2.2 ((h 4 9 (by decide)).symm.trans (h 6 9 (by decide)))

end Alternatives

/-!
## Boundary case

Does holding Billy’s miss fixed identify Suzy as a cause of the break?
-/

namespace Boundary
open Reconstruction
-- A throw and a recorded intermediate are different variables.
inductive Meaning where | intact | arrival
open Meaning
inductive Candidate where | suzy | billy
open Candidate
structure Record where
  s : Bool
  b : Bool
  x : Bool
  y : Bool
  deriving DecidableEq
def broken (r : Record) := r.x || r.y
def second (m : Meaning) (x b block : Bool) :=
  match m with
  | intact => b && !block && !x
  | arrival => b && !block
def ordinary (m : Meaning) (s b block : Bool) : Record :=
  ⟨s,b,s,second m s b block⟩
def remove (m : Meaning) (c : Candidate) (fixX fixY : Bool) : Record :=
  let s := match c with | suzy => false | billy => true
  let b := !s
  let x := if fixX then true else s
  let y := if fixY then (ordinary m true true false).y else second m x b false
  ⟨s,b,x,y⟩
def flips (m : Meaning) (c : Candidate) (fixX fixY : Bool) :=
  broken (ordinary m true true false) = true ∧ broken (remove m c fixX fixY) = false

theorem same_evidence (s b block : Bool) :
    broken (ordinary intact s b block) = broken (ordinary arrival s b block) := by
  cases s <;> cases b <;> cases block <;> rfl

theorem interventions (m : Meaning) (c : Candidate) (u v : Bool) :
    flips m c u v ↔ m = intact ∧ c = suzy ∧ u = false ∧ v = true := by
  cases m <;> cases c <;> cases u <;> cases v <;>
    simp [flips,broken,ordinary,remove,second]

-- A rival admissibility test for the four recorded variables.
-- Any obstacle is a latent circumstance used only for the feasibility check.
def admissible (allow : Prop) (m : Meaning) (r : Record) :=
  ∃ obstacle, (obstacle = true → allow) ∧ r = ordinary m r.s r.b obstacle
def qualifies (allow : Prop) (m : Meaning) (c : Candidate) :=
  ∃ u v, flips m c u v ∧ admissible allow m (remove m c u v)

theorem feasible (allow : Prop) (m : Meaning) (c : Candidate) :
    qualifies allow m c ↔ m = intact ∧ c = suzy ∧ allow := by
  constructor
  · rintro ⟨u,v,h,w,ok,result⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (interventions ..).mp h
    exact ⟨rfl,rfl,ok (by cases w <;> first | rfl | contradiction)⟩
  · rintro ⟨rfl,rfl,yes⟩
    exact ⟨false,true,(interventions ..).mpr ⟨rfl,rfl,rfl,rfl⟩,true,fun _ => yes,rfl⟩

theorem restored :
    ¬ qualifies False intact suzy ∧ qualifies True intact suzy ∧
    ¬ qualifies True intact billy ∧ ¬ qualifies True arrival suzy := by
  simp [feasible]

theorem different_tests (p : Nat) (hp : 2 < p) :
    Chain (relation false p) .lead .shatter ∧
    ¬ Chain (relation true p) .lead .shatter ∧
    ¬ flips intact suzy false false ∧ flips intact suzy false true ∧
    Would (distance true p) (missing .lead) (fun w => on .shatter w ∧ ¬ prompt w) := by
  have pos : 0 < p := by omega
  refine ⟨(preemption_iff false pos).mpr ⟨rfl,hp⟩,?_,?_,?_,(timing_contrast pos).2.1⟩
  · intro h
    cases ((preemption_iff true pos).mp h).1
  · simp [interventions]
  · simp [interventions]
-- Partial extension ignores the unmanipulated throw.
def extendsClamp (r : Record) :=
  ∃ b, let alt := ordinary intact r.s b false
       alt.y = r.y

theorem partial_control :
    let r := remove intact suzy false true
    extendsClamp r ∧ ¬ admissible False intact r ∧ admissible True intact r ∧
    (∀ b, (ordinary intact r.s b false).y = r.y → b ≠ r.b) := by
  refine ⟨⟨false,rfl⟩,?_,⟨true,fun _ => True.intro,rfl⟩,?_⟩
  · intro h
    exact restored.1 ⟨false,true,(different_tests 3 (by decide)).2.2.2.1,h⟩
  · intro b
    cases b <;> decide
end Boundary

/-!
## Related arguments

Does rejecting reverse dependence secure the chain by which the first of two rivals causes a
break?
-/

namespace Exchange

open Reconstruction Event

-- Both initiating events occur. The reserve bit here records initiation.
inductive Case where
  | actualCase | noLead | noRival | interrupted | rescued
  deriving DecidableEq
open Case

def outcome : Case → History
  | actualCase => ⟨true,true,true,true⟩
  | noLead => ⟨false,true,false,true⟩
  | noRival => ⟨true,false,true,true⟩
  | interrupted => ⟨true,true,false,false⟩
  | rescued => ⟨true,true,false,true⟩

def occurs (e : Event) (w : Case) := on e (outcome w)
def absent (e : Event) (w : Case) := ¬ occurs e w

-- A strongly centered ordering, including ties among alternatives.
def rate (a i r : Nat) : Case → Nat
  | actualCase => 0
  | noLead => a+1
  | noRival => 1
  | interrupted => i+1
  | rescued => r+1

def link (a i r : Nat) := Depends (rate a i r) actualCase occurs

theorem local_test (a i r : Nat) {x y : Event} (ne : x ≠ y) :
    link a i r x y ↔ Would (rate a i r) (absent x) (absent y) := by
  have cen (z) (h : z ≠ actualCase) : rate a i r actualCase < rate a i r z := by
    cases z <;> first | contradiction | exact Nat.zero_lt_succ _
  have all (e) : occurs e actualCase := by cases e <;> rfl
  exact centered_simplification (P := occurs) cen _ _ (all _) (all _) ne

theorem omissions (a i r : Nat) :
    StrictBest (rate a i r) (absent lead) noLead ∧
    StrictBest (rate a i r) (absent reserve) noRival := by
  constructor <;>
    refine ⟨by simp [absent,occurs,on,outcome],?_⟩ <;>
    intro z <;> cases z <;> simp [absent,occurs,on,outcome]

theorem starts (a i r : Nat) :
    link a i r lead flight ∧ ¬ link a i r lead shatter ∧
    (∀ y, ¬ Chain (link a i r) reserve y) := by
  obtain ⟨h,k⟩ := omissions a i r
  refine ⟨(local_test _ _ _ (by decide)).mpr ((strict_best_iff h _).mpr
    (by simp [absent,occurs,on,outcome])),?_,?_⟩
  · intro d
    exact ((strict_best_iff h (absent shatter)).mp d.2.2.2.2) rfl
  intro y chain
  obtain ⟨z,d⟩ := first_edge chain
  have miss := (strict_best_iff k (absent z)).mp d.2.2.2.2
  cases z <;> first | exact d.1 rfl | exact miss rfl

theorem middle (a i r : Nat) :
    link a i r flight shatter ↔ i < a ∧ i < r := by
  rw [local_test a i r (by decide)]
  have bad (w : Case) : absent shatter w ↔ w = interrupted := by
    cases w <;> simp [absent,occurs,outcome,on]
  have cut : absent flight interrupted := by simp [absent,occurs,outcome,on]
  constructor
  · rintro (none|⟨w,_,g,h⟩)
    · exact (none ⟨_,cut⟩).elim
    obtain rfl := (bad w).mp g
    have x := h noLead (by simp [absent,occurs,outcome,on]) (fun k => k rfl)
    have y := h rescued (by simp [absent,occurs,outcome,on]) (fun k => k rfl)
    simp [rate] at x y
    exact ⟨x,y⟩
  rintro ⟨j,k⟩
  refine .inr ⟨_,cut,(bad _).mpr rfl,?_⟩
  intro z
  cases z <;> simp [absent,occurs,outcome,on,rate,j,k]

theorem chain_iff (a i r : Nat) :
    Chain (link a i r) lead shatter ↔ i < a ∧ i < r := by
  constructor
  · intro c
    obtain ⟨z,h⟩ := last_link c
    cases z with
    | lead => exact ((starts ..).2.1 h).elim
    | reserve => exact ((starts ..).2.2 _ (.edge h)).elim
    | flight => exact (middle ..).mp h
    | shatter => exact (h.1 rfl).elim
  exact fun k => .step (.edge (starts ..).1) ((middle ..).mpr k)

theorem keep_starts (a i r : Nat) :
    Would (rate a i r) (absent flight) (fun w => occurs lead w ∧ occurs reserve w) ↔
      i < a ∨ r < a := by
  constructor
  · rintro (none|⟨w,m,g,h⟩)
    · exact (none ⟨interrupted,by simp [absent,occurs,on,outcome]⟩).elim
    have x := h noLead (by simp [absent,occurs,on,outcome]) (by simp [occurs,on,outcome])
    cases w <;> simp [absent,occurs,on,outcome,rate] at m g x <;> omega
  have enough (w : Case) (m : absent flight w) (g : occurs lead w ∧ occurs reserve w)
      (small : rate a i r w < rate a i r noLead) :
      Would (rate a i r) (absent flight) (fun z => occurs lead z ∧ occurs reserve z) := by
    refine .inr ⟨w,m,g,?_⟩
    intro z
    cases z <;> simp [absent,occurs,on,outcome,small]
  rintro (j|j)
  · exact enough interrupted (by simp [absent,occurs,on,outcome]) ⟨rfl,rfl⟩ (Nat.succ_lt_succ j)
  exact enough rescued (by simp [absent,occurs,on,outcome]) ⟨rfl,rfl⟩ (Nat.succ_lt_succ j)

theorem release :
    Would (rate 3 1 1) (absent flight) (fun w => occurs lead w ∧ occurs reserve w) ∧
    ¬ Chain (link 3 1 1) lead shatter ∧ Chain (link 3 1 2) lead shatter := by
  simp [keep_starts,chain_iff]

structure Mark where
  major : Bool
  prior : Fin 10
  later : Fin 10
  small : Fin 10

def mismatch (m : Mark) := m.prior.val + m.later.val
def cost (m : Mark) := (if m.major then 200 else 0) + 10 * mismatch m + m.small.val
def ahead (x y : Mark) :=
  (x.major = false ∧ y.major = true) ∨
  (x.major = y.major ∧ (mismatch x < mismatch y ∨
    (mismatch x = mismatch y ∧ x.small.val < y.small.val)))

theorem priorities (x y : Mark) : cost x < cost y ↔ ahead x y := by
  cases a : x.major <;> cases b : y.major <;> simp [cost,ahead,mismatch,a,b] <;> omega

theorem sending (back cut rescue : Mark) :
    Chain (link (cost back) (cost cut) (cost rescue)) lead shatter ↔
      ahead cut back ∧ ahead cut rescue := by rw [chain_iff,priorities,priorities]

def back : Mark := ⟨false,2,2,1⟩
def cut : Mark := ⟨false,0,3,1⟩
def restored (big : Bool) := Mark.mk big 1 0 2

theorem future_match :
    cut.prior < (restored false).prior ∧ cut.small < (restored false).small ∧
    ahead cut back ∧ ahead (restored false) cut ∧
    ¬ Chain (link (cost back) (cost cut) (cost (restored false))) lead shatter ∧
    Chain (link (cost back) (cost cut) (cost (restored true))) lead shatter := by
  simp only [sending,ahead]
  decide

def pastFirst (m : Mark) := (if m.major then 1000 else 0) +
  100 * m.prior.val + 10 * m.later.val + m.small.val

theorem amendment :
    Chain (link (pastFirst back) (pastFirst cut) (pastFirst (restored false))) lead shatter ∧
    ¬ link (pastFirst back) (pastFirst cut) (pastFirst (restored false)) lead shatter :=
  ⟨(chain_iff ..).mpr (by decide),(starts ..).2.1⟩

theorem suspended (a r : Nat) (h : a < r) :
    ¬ Would (rate a a r) (absent flight) (absent lead) ∧
    ¬ Would (rate a a r) (absent flight) (occurs lead) ∧
    ¬ Chain (link a a r) lead shatter := by
  have x : Nearest (rate a a r) (absent flight) noLead := by
    refine ⟨by simp [absent,occurs,on,outcome],?_⟩
    intro z
    cases z <;> simp [absent,occurs,on,outcome,rate] <;> omega
  have y : Nearest (rate a a r) (absent flight) interrupted := by
    refine ⟨by simp [absent,occurs,on,outcome],?_⟩
    intro z
    cases z <;> simp [absent,occurs,on,outcome,rate] <;> omega
  exact ⟨fun k => (at_every_nearest y k) rfl,
    fun k => Bool.false_ne_true (at_every_nearest (B := occurs lead) x k),fun k => Nat.lt_irrefl _ ((chain_iff ..).mp k).1⟩

-- Compare the two verdicts by matching their decisive alternatives only.
theorem baseline (p : Nat) (hp : 0 < p) :
    (Chain (link p 2 3) lead shatter ↔ Chain (relation false p) lead shatter) ∧
    ¬ Chain (relation true p) lead shatter ∧
    occurs reserve actualCase ∧ ¬ on reserve (actual false) ∧
    outcome noLead = otherThrow := by
  simp [chain_iff,preemption_iff _ hp,occurs,actual,outcome,on,otherThrow]

end Exchange

end Philosophy.Arguments.Preemption
end
