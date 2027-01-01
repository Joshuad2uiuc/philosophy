module

public import Std
import Philosophy.Logic.Paths

/-!
# Lewis — Counterfactual causation and preemption

Why credit Suzy’s throw if Billy’s stone would have broken the bottle anyway?
-/

@[expose] public section
namespace Philosophy.Arguments.Preemption

namespace Reconstruction

universe u v
variable {W : Type u} {E : Type v}

-- Rank is a distance from one fixed actual world, with ties permitted.
-- Lewis's strict comparison against every counterinstance.
def Would (rank : W → Nat) (A B : W → Prop) : Prop :=
  (¬ ∃ w, A w) ∨ ∃ w, A w ∧ B w ∧ ∀ z, A z → ¬ B z → rank w < rank z

def Nearest (rank : W → Nat) (A : W → Prop) (w : W) : Prop :=
  A w ∧ ∀ z, A z → rank w ≤ rank z

def StrictBest (rank : W → Nat) (A : W → Prop) (w : W) : Prop :=
  A w ∧ ∀ z, A z → z ≠ w → rank w < rank z

theorem at_every_nearest {rank : W → Nat} {A B : W → Prop} {w : W}
    (near : Nearest rank A w) (h : Would rank A B) : B w := by
  rcases h with impossible | ⟨v,hv,_,better⟩
  · exact (impossible ⟨w,near.1⟩).elim
  · exact Classical.byContradiction fun hn =>
      (Nat.not_lt_of_ge (near.2 v hv)) (better w near.1 hn)

theorem strict_best_iff {rank : W → Nat} {A : W → Prop} {w : W}
    (best : StrictBest rank A w) (B : W → Prop) :
    Would rank A B ↔ B w := by
  constructor
  · apply at_every_nearest
    refine ⟨best.1,?_⟩
    intro z hz
    by_cases same : z = w
    · rw [same]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (best.2 z hz same)
  · intro hb
    exact Or.inr ⟨w,best.1,hb,fun z hz hn => best.2 z hz (fun e => hn (e.symm ▸ hb))⟩

theorem all_nearest_iff {rank : W → Nat} {A : W → Prop} {w : W}
    (near : Nearest rank A w) (B : W → Prop) :
    Would rank A B ↔ ∀ z, Nearest rank A z → B z := by
  constructor
  · exact fun h _ hz => at_every_nearest hz h
  · intro all
    refine Or.inr ⟨w,near.1,all w near,?_⟩
    intro z hz hn
    apply Nat.lt_of_not_ge
    intro hzle
    exact hn (all z ⟨hz,fun v hv => Nat.le_trans hzle (near.2 v hv)⟩)

-- Both counterfactuals are part of dependence. Events are distinct
-- atomic occurrences by stipulation in the concrete model below.
def Depends (rank : W → Nat) (here : W) (occurs : E → W → Prop) (c e : E) : Prop :=
  c ≠ e ∧ occurs c here ∧ occurs e here ∧
  Would rank (occurs c) (occurs e) ∧
  Would rank (fun w => ¬ occurs c w) (fun w => ¬ occurs e w)

theorem centered_simplification {rank : W → Nat} {here : W} {P : E → W → Prop}
    (center : ∀ z, z ≠ here → rank here < rank z)
    (c e : E) (hc : P c here) (he : P e here) (diff : c ≠ e) :
    Depends rank here P c e ↔ Would rank (fun w => ¬ P c w) (fun w => ¬ P e w) := by
  have best : StrictBest rank (P c) here := ⟨hc,fun z _ => center z⟩
  exact ⟨fun h => h.2.2.2.2,fun h => ⟨diff,hc,he,(strict_best_iff best _).mpr he,h⟩⟩

inductive Chain (R : E → E → Prop) : E → E → Prop
  | edge {x y} (h : R x y) : Chain R x y
  | step {x y z} (first : Chain R x y) (last : R y z) : Chain R x z

theorem last_link {R : E → E → Prop} {x y : E} (h : Chain R x y) :
    ∃ z, R z y := by
  obtain ⟨z, _, last⟩ := Relation.TransGen.tail'_iff.mp ((Logic.Paths.nonempty Chain.rec).mp h)
  exact ⟨z, last⟩

theorem first_edge {R : E → E → Prop} {x y : E} (h : Chain R x y) :
    ∃ z, R x z := by
  obtain ⟨z, first, _⟩ := Relation.TransGen.head'_iff.mp ((Logic.Paths.nonempty Chain.rec).mp h)
  exact ⟨z, first⟩

-- Lead and reserve throws, a later stage of the lead stone's flight,
-- and a coarse shattering event. All sixteen histories are available.
inductive Event where
  | lead | reserve | flight | shatter
deriving DecidableEq

structure History where
  lead : Bool
  reserve : Bool
  flight : Bool
  shatter : Bool
deriving DecidableEq

def on : Event → History → Prop
  | .lead, w => w.lead = true
  | .reserve, w => w.reserve = true
  | .flight, w => w.flight = true
  | .shatter, w => w.shatter = true

def actual (late : Bool) : History := ⟨true,late,true,true⟩

-- In the early version, seeing the lead throw suppresses the reserve.
-- In the late version the reserve is already committed. Costs measure
-- violations of the four defaults, not the number of changed events.
def distance (late : Bool) (price : Nat) (w : History) :=
  (if w.lead then 0 else price) +
  (if w.reserve == (late || !w.lead) then 0 else 4) +
  (if w.flight == w.lead then 0 else 2) +
  (if w.shatter == (w.flight || w.reserve) then 0 else 1)

def relation (late : Bool) (price : Nat) :=
  Depends (distance late price) (actual late) on

def missing (e : Event) (w : History) := ¬ on e w

def otherThrow : History := ⟨false,true,false,true⟩
def intercepted (late : Bool) : History := ⟨true,late,false,late⟩
def solo : History := ⟨true,false,true,true⟩

theorem centered (late : Bool) {price : Nat} (pos : 0 < price) :
    ∀ z, z ≠ actual late → distance late price (actual late) < distance late price z := by
  rintro ⟨a,b,c,d⟩
  cases late <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [actual,distance] <;> omega

theorem without_lead (late : Bool) (price : Nat) :
    StrictBest (distance late price) (missing .lead) otherThrow := by
  refine ⟨by simp [missing,on,otherThrow],?_⟩
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [missing,on,otherThrow,distance] <;> omega

theorem without_reserve {price : Nat} (pos : 0 < price) :
    StrictBest (distance true price) (missing .reserve) solo := by
  refine ⟨by simp [missing,on,solo],?_⟩
  rintro ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [missing,on,solo,distance]
  omega

theorem interruption_closest (late : Bool) {price : Nat} (cost : 2 < price) :
    StrictBest (distance late price) (missing .flight) (intercepted late) := by
  refine ⟨by simp [missing,on,intercepted],?_⟩
  rintro ⟨a,b,c,d⟩
  cases late <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [missing,on,intercepted,distance] <;> omega

theorem backtracking_possible (late : Bool) {price : Nat} (cost : price ≤ 2) :
    Nearest (distance late price) (missing .flight) otherThrow := by
  refine ⟨by simp [missing,on,otherThrow],?_⟩
  rintro ⟨a,b,c,d⟩
  cases late <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [missing,on,otherThrow,distance] <;> omega

theorem no_direct (late : Bool) (price : Nat) :
    ¬ relation late price .lead .shatter := by
  intro h
  have gone := (strict_best_iff (without_lead late price) (missing .shatter)).mp h.2.2.2.2
  exact gone rfl

theorem no_reserve_dependence (late : Bool) {price : Nat} (pos : 0 < price) :
    ¬ relation late price .reserve .shatter := by
  intro h
  have called : late = true := h.2.1
  subst late
  have gone := (strict_best_iff (without_reserve pos) (missing .shatter)).mp h.2.2.2.2
  exact gone rfl

theorem reserve_no_chain (late : Bool) {price : Nat} (pos : 0 < price) (e : Event) :
    ¬ Chain (relation late price) .reserve e := by
  intro path
  obtain ⟨z,h⟩ := first_edge path
  have called : late = true := h.2.1
  subst late
  have gone := (strict_best_iff (without_reserve pos) (missing z)).mp h.2.2.2.2
  cases z with
  | reserve => exact h.1 rfl
  | lead | flight | shatter => exact gone rfl

theorem tied_interruption :
    Nearest (distance false 2) (missing .flight) otherThrow ∧
    Nearest (distance false 2) (missing .flight) (intercepted false) ∧
    on .shatter otherThrow ∧ ¬ on .shatter (intercepted false) := by
  have w := backtracking_possible false (Nat.le_refl 2)
  refine ⟨w,⟨by simp [missing,on,intercepted],?_⟩, rfl, by simp [on,intercepted]⟩
  exact fun z hz => w.2 z hz

theorem first_link (late : Bool) {price : Nat} (pos : 0 < price) :
    relation late price .lead .flight := by
  apply (centered_simplification (P := on) (centered late pos)
    .lead .flight rfl rfl (by decide)).mpr
  exact (strict_best_iff (without_lead late price) (missing .flight)).mpr (by
    simp [missing,on,otherThrow])

theorem second_link_iff (late : Bool) {price : Nat} (pos : 0 < price) :
    relation late price .flight .shatter ↔ late = false ∧ 2 < price := by
  unfold relation
  rw [centered_simplification (P := on) (centered late pos)
    .flight .shatter rfl rfl (by decide)]
  change Would (distance late price) (missing .flight) (missing .shatter) ↔ _
  by_cases cost : 2 < price
  · rw [strict_best_iff (interruption_closest late cost)]
    simp [cost,missing,on,intercepted]
  · have nearest := backtracking_possible late (Nat.le_of_not_gt cost)
    exact ⟨fun h => ((at_every_nearest nearest h) rfl).elim,fun h => (cost h.2).elim⟩

-- This concerns every finite path over the event vocabulary, with no
-- prior bound on path length. The final edge must enter shattering.
theorem preemption_iff (late : Bool) {price : Nat} (pos : 0 < price) :
    Chain (relation late price) .lead .shatter ↔ late = false ∧ 2 < price := by
  constructor
  · intro path
    obtain ⟨z,h⟩ := last_link path
    cases z with
    | lead => exact (no_direct _ _ h).elim
    | reserve => exact (no_reserve_dependence _ pos h).elim
    | flight => exact (second_link_iff late pos).mp h
    | shatter => exact (h.1 rfl).elim
  · intro conditions
    exact .step (.edge (first_link late pos)) ((second_link_iff late pos).mpr conditions)

theorem early_chain :
    Chain (relation false 8) .lead .shatter ∧ ¬ relation false 8 .lead .shatter :=
  ⟨(preemption_iff false (by decide : 0 < 8)).mpr ⟨rfl,by decide⟩, no_direct _ _⟩

theorem late_failure :
    ¬ Chain (relation true 8) .lead .shatter := by
  rw [preemption_iff true (by decide : 0 < 8)]
  simp

-- A prompt shattering is one at the earlier arrival time. In these
-- histories the reserve alone can produce only a later shattering.
def prompt (w : History) := on .shatter w ∧ on .flight w

theorem timing_contrast {price : Nat} (pos : 0 < price) :
    prompt (actual true) ∧
    Would (distance true price) (missing .lead) (fun w => on .shatter w ∧ ¬ prompt w) ∧
    Would (distance true price) (missing .reserve) prompt := by
  rw [strict_best_iff (without_lead true price),strict_best_iff (without_reserve pos)]
  simp [prompt,on,actual,otherThrow,solo]

-- In the 1973 example the rival cause also occurs. A reserve rock can
-- be raised in readiness without being released. Add that earlier event.
-- In these early histories, losing preparation costs 3 and removes the
-- reserve's default response to a missing lead, leaving all other rules.
-- The optional event label none denotes preparation. All of the old
-- event labels enter the enlarged vocabulary via some.
abbrev Scene := Bool × History

def preparedOn : Option Event → Scene → Prop
  | none, w => w.1 = true
  | some e, w => on e w.2

def expanded (p : Nat) (w : Scene) : Nat :=
  if w.1 then distance false p w.2 else
  3 + (if w.2.lead then 0 else p) +
  (if w.2.reserve then 4 else 0) +
  (if w.2.flight == w.2.lead then 0 else 2) +
  (if w.2.shatter == (w.2.flight || w.2.reserve) then 0 else 1)

def sceneHere : Scene := (true, actual false)

def dependence (p : Nat) := Depends (expanded p) sceneHere preparedOn

def off (e : Option Event) (w : Scene) := ¬ preparedOn e w

theorem expanded_center {p : Nat} (pos : 0 < p) :
    ∀ z, z ≠ sceneHere → expanded p sceneHere < expanded p z := by
  rintro ⟨ready,w⟩ h
  cases ready with
  | true =>
    exact centered false pos w (fun eq => h (by rw [eq]; rfl))
  | false =>
    simp only [sceneHere,actual,expanded,distance]
    simp
    omega

theorem earlier_event_missing {p : Nat} (pos : 0 < p) :
    StrictBest (expanded p) (off none) (false,solo) := by
  refine ⟨by simp [off,preparedOn],?_⟩
  rintro ⟨ready,⟨a,b,c,d⟩⟩ hm h
  cases ready with
  | true => exact (hm rfl).elim
  | false =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [expanded,solo] at * <;> omega

theorem reserve_released (p : Nat) :
    StrictBest (expanded p) (off (some .lead)) (true,otherThrow) := by
  refine ⟨(without_lead false p).1, ?_⟩
  rintro ⟨ready,w⟩ hm h
  cases ready with
  | true =>
    exact (without_lead false p).2 w hm (fun eq => h (by rw [eq]))
  | false =>
    have gone : w.lead = false := by simpa [off,preparedOn,on] using hm
    simp [expanded,otherThrow,distance,gone]
    omega

theorem expanded_interruption {p : Nat} (cost : 2 < p) :
    StrictBest (expanded p) (off (some .flight)) (true,intercepted false) := by
  refine ⟨(interruption_closest false cost).1, ?_⟩
  rintro ⟨ready,w⟩ hm h
  cases ready with
  | true =>
    exact (interruption_closest false cost).2 w hm (fun eq => h (by rw [eq]))
  | false =>
    simp [expanded,intercepted,distance]
    omega

theorem preparation_no_chain {p : Nat} (pos : 0 < p) (e : Option Event) :
    ¬ Chain (dependence p) none e := by
  intro path
  obtain ⟨z,h⟩ := first_edge path
  have gone := (strict_best_iff (earlier_event_missing pos) (off z)).mp h.2.2.2.2
  cases z with
  | none => exact h.1 rfl
  | some z =>
    cases z with
    | lead | flight | shatter => exact gone rfl
    | reserve => exact (show False from Bool.noConfusion h.2.2.1)

theorem joint_absence (p : Nat) :
    Would (expanded p) (fun w => off none w ∧ off (some .lead) w)
      (fun w => off (some .reserve) w ∧ off (some .shatter) w) := by
  let quiet : Scene := (false, ⟨false,false,false,false⟩)
  have best : StrictBest (expanded p) (fun w => off none w ∧ off (some .lead) w) quiet := by
    refine ⟨by simp [off,preparedOn,on,quiet], ?_⟩
    rintro ⟨ready,⟨lead,b,c,d⟩⟩ ⟨h,g⟩ diff
    cases ready with
    | true => exact (h rfl).elim
    | false =>
      cases lead with
      | true => exact (g rfl).elim
      | false =>
        cases b <;> cases c <;> cases d <;> simp [expanded,quiet] at * <;> omega
  rw [strict_best_iff best]
  simp [quiet,off,preparedOn,on]

theorem actual_rivals {p : Nat} (cost : 2 < p) :
    preparedOn none sceneHere ∧ preparedOn (some .lead) sceneHere ∧
    Would (expanded p) (off (some .lead))
      (fun w => preparedOn (some .reserve) w ∧ preparedOn (some .shatter) w) ∧
    ¬ dependence p (some .lead) (some .shatter) ∧
    Chain (dependence p) (some .lead) (some .shatter) ∧
    ¬ Chain (dependence p) none (some .shatter) := by
  have pos : 0 < p := by omega
  have first : dependence p (some .lead) (some .flight) := by
    apply (centered_simplification (P := preparedOn) (expanded_center pos)
      (some .lead) (some .flight) rfl rfl (by decide)).mpr
    exact (strict_best_iff (reserve_released p) (off (some .flight))).mpr
      (by simp [off,preparedOn,on,otherThrow])
  have second : dependence p (some .flight) (some .shatter) := by
    apply (centered_simplification (P := preparedOn) (expanded_center pos)
      (some .flight) (some .shatter) rfl rfl (by decide)).mpr
    exact (strict_best_iff (expanded_interruption cost) (off (some .shatter))).mpr
      (by simp [off,preparedOn,on,intercepted])
  refine ⟨rfl,rfl,(strict_best_iff (reserve_released p) _).mpr ⟨rfl,rfl⟩,
    ?_,.step (.edge first) second,preparation_no_chain pos _⟩
  intro edge
  have no := (strict_best_iff (reserve_released p) (off (some .shatter))).mp edge.2.2.2.2
  exact no rfl

end Reconstruction

end Philosophy.Arguments.Preemption
end
