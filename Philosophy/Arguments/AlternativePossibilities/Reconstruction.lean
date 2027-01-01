module

public import Std

/-!
# Frankfurt — Responsibility without alternatives

Can Black guarantee what Jones will do while leaving Jones’s actual grounds for responsibility
untouched?
-/

@[expose] public section
namespace Philosophy.Arguments.AlternativePossibilities

namespace Reconstruction

/- One moment of choice. Each move of Jones determines a nonempty cell
   of histories indexed by circumstances that Jones does not choose. -/
structure Motive where
  aware : Bool
  endorses : Bool
  competent : Bool
  deriving DecidableEq

structure History (A N : Type) where
  move : A
  circumstance : N

inductive Stage where | before | after

structure Setting (A N S : Type) where
  cue : History A N → S
  inclination : History A N → Bool
  motive : History A N → Motive

structure Trace where
  reason : Motive
  intervened : Bool
  intention : Bool
  deed : Bool

variable {A N S : Type}

def Can (P : History A N → Prop) : Prop := ∃ h, P h

/-- One move ensures P under every open circumstance. -/
def Ensures (P : History A N → Prop) : Prop :=
  ∃ a : A, ∀ n : N, P ⟨a, n⟩

theorem ensures_possible (n : N) {P : History A N → Prop} (h : Ensures P) : Can P := by
  obtain ⟨a, all⟩ := h
  exact ⟨⟨a, n⟩, all n⟩

def off : S → Bool := fun _ => false

namespace Setting

variable (g : Setting A N S) (p : S → Bool) (d : Stage)

def fires (h : History A N) := p (g.cue h)

def intention (h : History A N) :=
  match d with
  | .before => g.fires p h || g.inclination h
  | .after => g.inclination h

def deed (h : History A N) := g.fires p h || g.intention p d h

def trace (h : History A N) : Trace :=
  ⟨g.motive h, g.fires p h, g.intention p d h, g.deed p d h⟩

def Forced := ∀ h, g.deed p d h = true

def PredictsHere (h : History A N) :=
  ∀ k, g.cue k = g.cue h → g.inclination k = true

theorem action_equation (h : History A N) :
    g.deed p d h = (g.fires p h || g.inclination h) := by
  cases d <;> cases e : g.fires p h <;> simp [deed, intention, e]

theorem guarantee_iff :
    g.Forced p d ↔ ∀ h, g.inclination h = false → g.fires p h = true := by
  constructor
  · intro guaranteed h no
    have yes := guaranteed h
    rw [action_equation, no, Bool.or_false] at yes
    exact yes
  · intro catches h
    rw [action_equation]
    cases e : g.inclination h with
    | true => exact Bool.or_true _
    | false => exact (Bool.or_false _).trans (catches h e)

theorem dormant_trace {h : History A N} (quiet : g.fires p h = false) :
    g.trace p d h = g.trace off d h := by
  cases d <;> simp [trace, deed, intention, quiet, show g.fires off h = false from rfl]

/-- The indicator must rule out contrary inclinations on the particular
    signal where Black stays his hand. It need not do so on every signal. -/
theorem indicator_iff (h : History A N) :
    (∃ policy, g.Forced policy d ∧ g.fires policy h = false) ↔ g.PredictsHere h := by
  classical
  constructor
  · rintro ⟨policy, total, quiet⟩ k same
    have silent : g.fires policy k = false := by
      unfold fires
      rw [same]
      exact quiet
    have eq := total k
    rw [action_equation, silent, Bool.false_or] at eq
    exact eq
  · intro predicts
    let policy := fun s => decide (s ≠ g.cue h)
    refine ⟨policy, (g.guarantee_iff _ d).mpr ?_, by simp [fires, policy]⟩
    intro k no
    have ne : g.cue k ≠ g.cue h := fun eq => Bool.noConfusion (no.symm.trans (predicts k eq))
    exact decide_eq_true ne

/-- If the same warning can precede a different unforced choice,
    a policy dormant here leaves a genuine contrary history open. -/
theorem imperfect_sign {h k : History A N} (quiet : g.fires p h = false)
    (same : g.cue k = g.cue h) (different : g.inclination k = false) :
    g.deed p d k = false ∧ ¬ g.Forced p d := by
  have no : g.deed p d k = false := by
    rw [action_equation, different, Bool.or_false]
    unfold fires
    rw [same]
    exact quiet
  exact ⟨no, fun total => Bool.noConfusion (no.symm.trans (total k))⟩

/-- A demand for *no* unnecessary intervention across all histories
    is stricter than actual nonintervention. -/
theorem perfect_monitor_iff :
    (∃ policy, g.Forced policy d ∧
      ∀ k, g.inclination k = true → g.fires policy k = false) ↔
    ∀ u v, g.cue u = g.cue v → g.inclination u = g.inclination v := by
  classical
  constructor
  · rintro ⟨policy, total, noFalseAlarm⟩ u v eq
    have predicted (h) : g.inclination h = !(policy (g.cue h)) := by
      cases e : g.inclination h with
      | false =>
        have trigger : policy (g.cue h) = true := (g.guarantee_iff _ _).mp total h e
        rw [trigger]
        rfl
      | true =>
        have trigger : policy (g.cue h) = false := noFalseAlarm h e
        rw [trigger]
        rfl
    rw [predicted u, predicted v, eq]
  · intro unique
    let policy := fun s => decide (∃ h, g.cue h = s ∧ g.inclination h = false)
    refine ⟨policy, (g.guarantee_iff _ _).mpr ?_, ?_⟩
    · exact fun h e => decide_eq_true ⟨h, rfl, e⟩
    · intro h yes
      apply decide_eq_false
      rintro ⟨k, same, no⟩
      exact Bool.noConfusion (no.symm.trans ((unique _ _ same).trans yes))

theorem stages (h : History A N) :
    g.intention p .before h = g.deed p .before h ∧
    g.intention p .after h = g.inclination h ∧
    g.deed p .before h = g.deed p .after h := by
  rw [action_equation, action_equation]
  exact ⟨rfl, rfl, rfl⟩

/-- If Jones could have produced the contrary inclination on his own,
    he can ensure a different path, even under a successful controller. -/
theorem route_alternative (total : g.Forced p d)
    (openMove : Ensures (fun k => g.inclination k = false)) :
    Ensures (fun k => g.fires p k = true) ∧
    ¬ Can (fun k => g.deed p d k = false) := by
  obtain ⟨a, acts⟩ := openMove
  exact ⟨⟨a, fun n => (g.guarantee_iff p d).mp total _ (acts n)⟩,
    fun ⟨k, no⟩ => Bool.noConfusion (no.symm.trans (total k))⟩

/-- Source-based responsibility and an actual-sequence challenge to
    the outcome reading of the Principle of Alternate Possibilities. -/
def PAP (assess : Trace → Prop) :=
  ∀ h, assess (g.trace p d h) → Can (fun k => g.deed p d k ≠ g.deed p d h)

theorem actual_sequence (assess : Trace → Prop) (h : History A N)
    (unassisted : assess (g.trace off d h)) (total : g.Forced p d)
    (quiet : g.fires p h = false) :
    assess (g.trace p d h) ∧ ¬ g.PAP p d assess := by
  have actual := (g.dormant_trace p d quiet).symm ▸ unassisted
  refine ⟨actual, fun pap => ?_⟩
  obtain ⟨k, diff⟩ := pap h actual
  exact diff ((total k).trans (total h).symm)

/-- A stronger criterion can look beyond the actual trace and require
    the agent's control over the result. -/
def Leeway (assess : Trace → Prop) (h : History A N) :=
  assess (g.trace p d h) ∧ Ensures (fun k => g.deed p d k ≠ g.deed p d h)

theorem no_leeway (assess : Trace → Prop) (total : g.Forced p d) (h : History A N) :
    ¬ g.Leeway p d assess h := by
  rintro ⟨_, a, all⟩
  exact all h.circumstance ((total _).trans (total h).symm)

end Setting

def attribution (e : Trace) : Prop :=
  e.reason.aware = true ∧ e.reason.endorses = true ∧ e.reason.competent = true ∧
  e.intervened = false ∧ e.intention = true ∧ e.deed = true

def ownReason (wants : Bool) : Motive := ⟨true, wants, true⟩

/- Jones can settle his unassisted choice with a move. The hidden
   controller detects the sign before a final intention is formed. -/
def jones : Setting Bool Unit Bool :=
  ⟨fun h => h.move, fun h => h.move, fun h => ownReason h.move⟩

def black : Bool → Bool := Bool.not
def actual : History Bool Unit := ⟨true, ()⟩

theorem black_guarantees (d : Stage) : jones.Forced black d := by
  apply (jones.guarantee_iff _ _).mpr
  intro h no
  change h.move = false at no
  change (!h.move) = true
  rw [no]
  rfl

theorem jones_four (d : Stage) :
    jones.Leeway off d attribution actual ∧
    attribution (jones.trace black d actual) ∧
    ¬ jones.PAP black d attribution ∧ ¬ jones.Leeway black d attribution actual := by
  have base : jones.Leeway off d attribution actual := by
    cases d <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      false, fun _ => by exact (by decide : false ≠ true)⟩
  have hit := jones.actual_sequence black d attribution actual base.1 (black_guarantees d) rfl
  exact ⟨base, hit.1, hit.2, jones.no_leeway _ _ _ (black_guarantees d) actual⟩

theorem intention_differs :
    ¬ Can (fun k => jones.intention black .before k = false) ∧
    Ensures (fun k => jones.intention black .after k = false) ∧
    Ensures (fun k => jones.fires black k = true) := by
  refine ⟨?_, ⟨false, fun _ => rfl⟩, ⟨false, fun _ => rfl⟩⟩
  rintro ⟨k, no⟩
  exact Bool.noConfusion (no.symm.trans ((jones.stages black k).1.trans
    (black_guarantees .before k)))

/- An unreliable early cue. An opposed unassisted choice can accompany
   the identical signal, so every dormant policy permits avoidance. -/
def unreliable : Setting Bool Unit Bool := { jones with cue := fun _ => true }

theorem dilemma (p : Bool → Bool) (d : Stage) (quiet : unreliable.fires p actual = false) :
    Ensures (fun k => unreliable.deed p d k = false) ∧ ¬ unreliable.Forced p d := by
  have bad := unreliable.imperfect_sign p d (k := ⟨false, ()⟩) quiet rfl rfl
  exact ⟨⟨false, fun _ => bad.1⟩, bad.2⟩

/- The sign has two possible values but Jones cannot produce the
   warning at will. Alarm permits both inclinations. -/
def blush : Setting Bool Bool Bool where
  cue := fun h => h.circumstance
  inclination := fun h => h.circumstance || h.move
  motive := fun h => ownReason (h.circumstance || h.move)

theorem flicker :
    blush.Forced black .before ∧ blush.fires black ⟨true, true⟩ = false ∧
    Can (fun k => blush.fires black k = true) ∧
    ¬ Ensures (fun k => blush.fires black k = true) ∧
    ¬ (∃ p, blush.Forced p .before ∧
      ∀ k, blush.inclination k = true → blush.fires p k = false) := by
  have guaranteed : blush.Forced black .before := by
    apply (blush.guarantee_iff _ _).mpr
    intro h no
    have fail : h.circumstance = false :=
      (Bool.or_eq_false_iff.mp no).1
    change (!h.circumstance) = true
    rw [fail]
    rfl
  refine ⟨guaranteed, rfl, ⟨⟨true, false⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨a, gets⟩
    have bad : false = true := gets true
    exact Bool.noConfusion bad
  · rw [blush.perfect_monitor_iff]
    intro fixed
    have bad : false = true := fixed ⟨false, false⟩ ⟨true, false⟩ rfl
    exact Bool.noConfusion bad

/-- Alternative act individuation. Doing it from one's own reasons
    is false whenever the route is controlled, even if A occurs. -/
def unaided (e : Trace) := e.deed && !e.intervened

theorem finer_target (d : Stage) :
    attribution (jones.trace black d actual) ∧
    Ensures (fun k => unaided (jones.trace black d k) ≠
      unaided (jones.trace black d actual)) ∧
    ¬ Can (fun k => jones.deed black d k ≠ jones.deed black d actual) := by
  refine ⟨(jones_four d).2.1, ⟨false, ?_⟩, ?_⟩
  · intro n
    cases d <;> exact (by decide : false ≠ true)
  · rintro ⟨k, diff⟩
    exact diff ((black_guarantees d k).trans (black_guarantees d actual).symm)

/-- A known threat can enter the agent's deliberation without firing.
    This changes the motive input, violating the trace-transfer premise. -/
def intimidated : Setting Bool Unit Bool :=
  { jones with motive := fun _ => ownReason false }

theorem threat_matters :
    intimidated.fires black actual = false ∧
    intimidated.deed black .before actual = jones.deed off .before actual ∧
    attribution (jones.trace off .before actual) ∧
    ¬ attribution (intimidated.trace black .before actual) :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun h => Bool.noConfusion h.2.1⟩

end Reconstruction

end Philosophy.Arguments.AlternativePossibilities
end
