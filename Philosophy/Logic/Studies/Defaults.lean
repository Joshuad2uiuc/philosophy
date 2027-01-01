module

public import Std

/-!
# Two ways to choose the normal cases

For preferential consequence see Strasser and Antonelli, “Non-monotonic Logic”,
§3.6, and Kraus, Lehmann and Magidor (1990), §5.2, Definition 16. We interpret
formulas by predicates on states. The examples compare a smooth strict partial
order with an order induced by numerical ranks.

For circumscription see Thomason, “Logic-Based Artificial Intelligence”, §3.3,
and McCarthy, “Applications of Circumscription to Formalizing Common Sense
Knowledge”, “A New Version of Circumscription”. We use the model comparison for
one minimized predicate on a common domain. The models agree on the fixed data
and may differ on the remaining data.

The illustrations and their orders, evidence and abnormality assignments are
choices made here. No representation or completeness theorem is assumed.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Defaults

variable {W : Type}

/-- A state survives the evidence and no surviving state outranks it. -/
def Best (better : W → W → Prop) (p : W → Prop) (x : W) : Prop :=
  p x ∧ ∀ y, p y → ¬ better y x

def Normally (better : W → W → Prop) (p q : W → Prop) : Prop :=
  ∀ x, Best better p x → q x

/-- Smoothness for the full predicate language. -/
def Smooth (better : W → W → Prop) : Prop :=
  ∀ (p : W → Prop) x, p x → Best better p x ∨ ∃ y, Best better p y ∧ better y x

/-- Adding a normal conclusion as evidence leaves the preferred states unchanged. -/
theorem cumulative {better : W → W → Prop} {p q : W → Prop}
    (smooth : Smooth better) (normal : Normally better p q) (x : W) :
    Best better (fun w => p w ∧ q w) x ↔ Best better p x := by
  constructor
  · intro h
    rcases smooth p x h.1.1 with hx | ⟨y, hy, higher⟩
    · exact hx
    · exact (h.2 y ⟨hy.1, normal y hy⟩ higher).elim
  · exact fun h => ⟨⟨h.1, normal x h⟩, fun y hy => h.2 y hy.1⟩

def Ranked (score : W → Nat) (y x : W) : Prop := score y < score x

/-- Rational monotony with an explicit best state compatible with the new evidence. -/
theorem rational_monotony {score : W → Nat} {p q r : W → Prop}
    (normal : Normally (Ranked score) p q)
    (compatible : ∃ y, Best (Ranked score) p y ∧ r y) :
    Normally (Ranked score) (fun w => p w ∧ r w) q := by
  obtain ⟨y, hy, ry⟩ := compatible
  intro x hx
  apply normal x
  refine ⟨hx.1.1, ?_⟩
  intro z hz lower
  have h₁ := hy.2 z hz
  have h₂ := hx.2 y ⟨hy.1, ry⟩
  unfold Ranked at *
  omega

namespace Commute

/- A normal train arrives on time. During a stoppage the commuter waits unless
a replacement bus runs. A detour delays that bus. The rank encodes the relative
normality of these stories. -/
inductive Trip where
  | train | wait | bus | detour
  deriving DecidableEq

open Trip

def score : Trip → Nat
  | train => 0
  | wait => 1
  | bus => 2
  | detour => 3

def onTime (x : Trip) : Prop := x ≠ wait ∧ x ≠ detour
def busRuns (x : Trip) : Prop := x = bus ∨ x = detour
def stoppage (x : Trip) : Prop := x ≠ train

/-- The delay is positively predicted during the stoppage.
Each of the three evidence sets has a best trip. -/
theorem disrupted_service :
    Normally (Ranked score) (fun _ => True) onTime ∧
    Normally (Ranked score) stoppage (fun x => ¬ onTime x) ∧
    ¬ Normally (Ranked score) stoppage onTime ∧
    Normally (Ranked score) (fun x => stoppage x ∧ busRuns x) onTime ∧
    Best (Ranked score) (fun _ => True) train ∧
    Best (Ranked score) stoppage wait ∧
    Best (Ranked score) (fun x => stoppage x ∧ busRuns x) bus := by
  have waiting : Best (Ranked score) stoppage wait := by
    refine ⟨nofun, ?_⟩
    intro y hy
    cases y <;> simp_all [stoppage, Ranked, score]
  refine ⟨?_, ?_, fun h => (h wait waiting).1 rfl, ?_, ?_, waiting, ?_⟩
  · intro x hx
    have hx' := hx.2 train trivial
    cases x <;> simp_all [onTime, Ranked, score]
  · intro x hx
    have ha := hx.1
    have hb := hx.2 wait waiting.1
    cases x <;> simp_all [onTime, stoppage, Ranked, score]
  · intro x hx
    have ha := hx.1.2
    have hb := hx.2 bus ⟨nofun, .inl rfl⟩
    cases x <;> simp_all [busRuns, onTime, Ranked, score]
  · exact ⟨trivial, fun _ _ => Nat.not_lt_zero _⟩
  · refine ⟨⟨nofun, .inl rfl⟩, ?_⟩
    intro y hy
    rcases hy.2 with rfl | rfl <;> unfold Ranked <;> decide

end Commute

namespace Delivery

/- Two punctual deliveries and a late evening one. In the first ordering
only the morning delivery outranks the late one. In the second both do. -/
inductive Run where
  | morning | evening | late
  deriving DecidableEq

open Run

def preferred (y x : Run) : Prop := y = morning ∧ x = late
def punctual (x : Run) : Prop := x ≠ late
def afterWork (x : Run) : Prop := x ≠ morning

def score : Run → Nat
  | late => 1
  | _ => 0

theorem strict_order :
    (∀ x, ¬ preferred x x) ∧ (∀ x y z, preferred x y → preferred y z → preferred x z) := by
  exact ⟨fun _ h => Run.noConfusion (h.1.symm.trans h.2), fun _ _ _ h k => ⟨h.1, k.2⟩⟩

theorem smooth : Smooth preferred := by
  intro p x hx
  by_cases h : p morning ∧ x = late
  · exact .inr ⟨morning, ⟨h.1, fun _ _ k => Run.noConfusion k.2⟩, rfl, h.2⟩
  · exact .inl ⟨hx, fun _ hy k => h ⟨k.1 ▸ hy, k.2⟩⟩

/-- Evening delivery agrees with an initially best outcome. Restricting to
evenings nevertheless lets in the late delivery under the partial order. -/
theorem evening_evidence :
    Normally preferred (fun _ => True) punctual ∧
    Best preferred (fun _ => True) evening ∧ afterWork evening ∧
    Best preferred afterWork late ∧ ¬ Normally preferred afterWork punctual ∧
    Normally (Ranked score) afterWork punctual := by
  have newlyBest : Best preferred afterWork late :=
    ⟨nofun, fun _ hy h => hy h.1⟩
  refine ⟨?_, ⟨trivial, fun _ _ h => Run.noConfusion h.2⟩, nofun, newlyBest,
    fun h => h late newlyBest rfl, ?_⟩
  · rintro _ hx rfl
    exact hx.2 morning trivial ⟨rfl, rfl⟩
  · have initial : Normally (Ranked score) (fun _ => True) punctual := by
      rintro _ hx rfl
      exact hx.2 evening trivial (by unfold Ranked; decide)
    have kept := rational_monotony (r := afterWork) initial
      ⟨evening, ⟨trivial, fun _ _ => Nat.not_lt_zero _⟩, nofun⟩
    exact fun x h => kept x ⟨⟨trivial, h.1⟩, fun y hy => h.2 y hy.2⟩

end Delivery

/-- One model improves another when the fixed data agree and the extension of
the abnormality predicate is a proper subset. -/
def Improves {D I : Type} (fixed : W → D) (ab : W → I → Prop) (y x : W) : Prop :=
  fixed y = fixed x ∧ (∀ i, ab y i → ab x i) ∧ ∃ i, ab x i ∧ ¬ ab y i

/-- If a fault-free alternative is available with the same fixed data, no
minimal model in this class can have any faults. -/
theorem no_faults {D I : Type} {fixed : W → D} {ab : W → I → Prop} {p : W → Prop}
    {x y : W} (best : Best (Improves fixed ab) p x)
    (available : p y) (same : fixed y = fixed x) (clean : ∀ i, ¬ ab y i) :
    ∀ i, ¬ ab x i := by
  exact fun i hi => best.2 y available
    ⟨same, fun j hj => (clean j hj).elim, i, hi, clean i⟩

namespace Door

/- The door starts open. Someone walks to a desk. Our inertia rule permits a
closed door afterwards only with an exception. An exception need not close it. -/
structure Outcome where
  stillOpen : Bool
  exception : Bool

def inertia (w : Outcome) : Prop := w.stillOpen = true ∨ w.exception = true
def abnormal (w : Outcome) (_ : Unit) : Prop := w.exception = true
def free := Improves (fun _ => ()) abnormal
def frozen := Improves Outcome.stillOpen abnormal

/-- With a variable final state, minimization predicts persistence. Treating the
final state as a fixed parameter shields the closed outcome from comparison.
An independent observation of closure forces an exception even with free variation. -/
theorem frame_choice :
    Best free inertia ⟨true, false⟩ ∧
    Normally free inertia (fun w => w.stillOpen = true) ∧
    Best frozen inertia ⟨false, true⟩ ∧
    ¬ Normally frozen inertia (fun w => w.stillOpen = true) ∧
    Best free (fun w => inertia w ∧ w.stillOpen = false) ⟨false, true⟩ ∧
    Normally free (fun w => inertia w ∧ w.stillOpen = false) (fun w => w.exception = true) := by
  have forced : ∀ w : Outcome, inertia w → w.stillOpen = false → w.exception = true := by
    rintro w (h | h) closed
    · exact Bool.noConfusion (h.symm.trans closed)
    · exact h
  have shut : Best frozen inertia ⟨false, true⟩ :=
    ⟨.inr rfl, fun y hy h => h.2.2.elim fun _ k => k.2 (forced y hy h.1)⟩
  refine ⟨?_, ?_, shut, fun h => Bool.noConfusion (h _ shut), ?_,
    fun w h => forced w h.1.1 h.1.2⟩
  · exact ⟨.inl rfl, fun _ _ h => h.2.2.elim fun _ k => Bool.noConfusion k.1⟩
  · intro x hx
    exact hx.1.resolve_right (no_faults (y := ⟨true, false⟩) hx (.inl rfl) rfl
      (fun _ => nofun) ())
  · exact ⟨⟨.inr rfl, rfl⟩, fun y hy h => h.2.2.elim fun _ k => k.2 (forced y hy.1 hy.2)⟩

end Door

namespace Lamps

/- Both lamps are dark. Each needs either a failed common power supply or a
fault in its own bulb. All eight patterns of faults are available for comparison. -/
inductive Component where
  | supply | left | right
  deriving DecidableEq

open Component

abbrev Faults := Component → Bool

def dark (f : Faults) : Prop :=
  (f supply = true ∨ f left = true) ∧ (f supply = true ∨ f right = true)

def subsetOrder := Improves (fun _ => ()) (fun (f : Faults) i => f i = true)

def count (f : Faults) : Nat := (f supply).toNat + (f left).toNat + (f right).toNat

def outage : Faults
  | supply => true
  | _ => false

def blown (i : Component) : Bool := !outage i

/-- Both explanations are minimal under inclusion. Minimizing the number
of faults instead singles out a power failure. -/
theorem two_lamps :
    Best subsetOrder dark outage ∧ Best subsetOrder dark blown ∧
    ¬ Best subsetOrder dark (fun _ => true) ∧
    ¬ Normally subsetOrder dark (fun f => f supply = true) ∧
    Best (Ranked count) dark outage ∧ Normally (Ranked count) dark (fun f => f supply = true) := by
  have one : dark outage := ⟨.inl rfl, .inl rfl⟩
  have two : Best subsetOrder dark blown := by
    refine ⟨⟨.inr rfl, .inr rfl⟩, ?_⟩
    rintro y hy ⟨_, sub, i, failed, works⟩
    have intact : y supply ≠ true := fun h => Bool.noConfusion (sub supply h)
    cases i with
    | supply => exact Bool.noConfusion failed
    | left => exact works (hy.1.resolve_left intact)
    | right => exact works (hy.2.resolve_left intact)
  refine ⟨⟨one, ?_⟩, two, ?_, fun h => Bool.noConfusion (h _ two), ⟨one, ?_⟩, ?_⟩
  · rintro y hy ⟨_, sub, i, failed, works⟩
    cases i with
    | supply => exact works (hy.1.resolve_right (fun h => Bool.noConfusion (sub left h)))
    | left | right => exact Bool.noConfusion failed
  · exact fun h => h.2 outage one ⟨rfl, fun _ _ => rfl, left, rfl, nofun⟩
  · intro y hy
    rcases hy.1 with h | h <;> simp [Ranked, count, outage, h] <;> omega
  · intro x hx
    by_cases h : x supply = true
    · exact h
    have better := hx.2 outage one
    simp [Ranked, count, outage, h, hx.1.1.resolve_left h, hx.1.2.resolve_left h] at better

end Lamps

end Philosophy.Logic.Studies.Defaults
