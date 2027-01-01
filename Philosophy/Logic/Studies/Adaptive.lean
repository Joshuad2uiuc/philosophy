module

public import Philosophy.Logic.Studies.MinimalLP

/-!
# Adaptive reasoning with atomic contradictions

The SEP entry [Paraconsistent Logic, §3.4](https://plato.stanford.edu/entries/logic-paraconsistent/#AdapLogi)
gives a chain of defeasible inferences. We use LP as the lower limit logic.
An abnormality is the conjunction of an atom and its negation. Atoms index
these formulas using `MinimalLP.holds_clash`.

Diderik Batens, *Tutorial on Inconsistency-Adaptive Logics*, §§5–8 and 12,
especially Definitions 3 and 7–11. We model the Reliability marking rule on
the disjunctions established so far, and compare the two semantic strategies.
For these abnormalities Minimal Abnormality is the existing LPm model test.
We do not implement a whole dynamic proof system or prove completeness.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Adaptive
open Philosophy.Logic.Bilateral
open Philosophy.Logic.Studies.MinimalLP

universe u
variable {α : Type u}

/-- A finite disjunction of abnormalities, read by its LP truth condition.
Order and repetitions have no effect. -/
def Hit (v : α → Evidence) (d : List α) := ∃ a ∈ d, v a = .glut

def Forced (Γ : Premises α) (d : List α) :=
  ∀ v, Models LP Γ v → Hit v d

/-- At least one *minimal* disjunction on record contains this abnormality.
Use the current record during a proof, and all LP consequences for semantics. -/
def Unreliable (record : List α → Prop) (a : α) :=
  ∃ d, record d ∧ a ∈ d ∧ ∀ e, record e → e ⊆ d → d ⊆ e

/-- A line with condition c is licensed by LP if the conclusion or one of
its exceptions holds in every model of the premises. -/
def Line (Γ : Premises α) (c : List α) (p : Formula α) :=
  ∀ v, Models LP Γ v → Holds v p ∨ Hit v c

def Marked (record : List α → Prop) (c : List α) :=
  ∃ a ∈ c, Unreliable record a

/-- A reliable model confines its contradictory atoms to the union of
minimal forced disjunctions. It need not itself minimize contradictions. -/
structure Reliable (Γ : Premises α) (v : α → Evidence) : Prop where
  model : Models LP Γ v
  allowed : ∀ a, v a = .glut → Unreliable (Forced Γ) a

def Follows (Γ : Premises α) (p : Formula α) :=
  ∀ v, Reliable Γ v → Holds v p

variable {Γ : Premises α} {c d : List α} {p : Formula α}

theorem line_sound (line : Line Γ c p) (clear : ¬Marked (Forced Γ) c) :
    Follows Γ p := by
  intro v m
  apply (line v m.model).resolve_right
  rintro ⟨a, h, g⟩
  exact clear ⟨a, h, m.allowed a g⟩

/-- Conditional disjunctive syllogism. -/
theorem either_line {a : α} (either : Γ ((Formula.atom a).disj p))
    (denial : Γ (Formula.atom a).neg) : Line Γ [a] p := by
  intro v m
  rcases (holds_disj ..).mp (m.holds _ either) with yes | h
  · exact .inr ⟨a, by simp, (holds_clash a).mp
      ((holds_conj ..).mpr ⟨yes, m.holds _ denial⟩)⟩
  · exact .inl h

theorem least_record {record : List α → Prop} (known : record d)
    (least : ∀ e, record e → d ⊆ e) (a : α) : Unreliable record a ↔ a ∈ d := by
  constructor
  · rintro ⟨e, h, mem, small⟩
    exact small d known (least e h) mem
  · exact fun mem => ⟨d, known, mem, fun e h _ => least e h⟩

/-- Special case useful for the examples. The premises force a conflict on
the list and admit a model with each listed conflict in isolation. -/
structure Alternatives (Γ : Premises α) (d : List α) : Prop where
  required : Forced Γ d
  single : ∀ a ∈ d, ∃ v, Models LP Γ v ∧ ∀ b, v b = .glut ↔ b = a

theorem Alternatives.risk (h : Alternatives Γ d) (a : α) :
    Unreliable (Forced Γ) a ↔ a ∈ d := by
  refine least_record h.required ?_ a
  intro e forced b mem
  obtain ⟨v, m, only⟩ := h.single b mem
  obtain ⟨i, hi, clashAt⟩ := forced v m
  exact (only i |>.mp clashAt) ▸ hi

/-- In this family, every minimally abnormal model is reliable. -/
theorem Alternatives.reliable (h : Alternatives Γ d) {v : α → Evidence}
    (m : Minimal Γ v) : Reliable Γ v := by
  obtain ⟨a, mem, g⟩ := h.required v m.model
  obtain ⟨w, model, only⟩ := h.single a mem
  have sub : Included w v := by
    intro b hw
    rwa [(only b).mp hw]
  refine ⟨m.model, ?_⟩
  intro b hb
  rw [(only b).mp (m.reverse model sub b hb)]
  exact (h.risk a).mpr mem

theorem Alternatives.to_minimal (h : Alternatives Γ d) (r : Follows Γ p) : Consequence Γ p :=
  fun v m => r v (h.reliable m)

theorem minimal_single {v : α → Evidence} {a : α} (m : Models LP Γ v)
    (only : ∀ b, v b = .glut ↔ b = a) (forced : Forced Γ d) :
    Minimal Γ v := by
  refine ⟨m, ?_⟩
  rintro w model ⟨sub, i, g, dropped⟩
  obtain ⟨j, _, clashAt⟩ := forced w model
  have eq := ((only i).mp g).trans ((only j).mp (sub j clashAt)).symm
  exact dropped (eq.symm ▸ clashAt)

namespace Chain

/-- SEP §3.4 in order. The four letters stand for power, relay, signal
and trip. The disjunctions are inclusive and carry no causal assumptions. -/
inductive Atom where | power | relay | signal | trip
open Atom Formula

def reports : Premises Atom := fun f =>
  f = atom power ∨ f = disj (neg (atom power)) (atom relay) ∨
  f = disj (neg (atom relay)) (atom signal) ∨ f = neg (atom signal) ∨
  f = disj (atom signal) (atom trip)

abbrev suspects := [power, relay, signal]

theorem chain : Forced reports suspects := by
  intro v m
  have start := m.holds _ (.inl rfl)
  have stop := m.holds _ (.inr (.inr (.inr (.inl rfl))))
  rcases (holds_disj ..).mp (m.holds _ (.inr (.inl rfl))) with hp | hr
  · exact ⟨power, by simp [suspects], glut start hp⟩
  rcases (holds_disj ..).mp (m.holds _ (.inr (.inr (.inl rfl)))) with hn | hs
  · exact ⟨relay, by simp [suspects], glut hr hn⟩
  · exact ⟨signal, by simp [suspects], glut hs stop⟩

/-- A single clash can interrupt the chain at any of its three links. -/
def interrupt : Atom → Atom → Evidence
  | power, power | relay, relay | signal, signal => .glut
  | relay, power | signal, power | signal, relay | power, trip | relay, trip => .trueOnly
  | _, _ => .falseOnly

theorem isolated (a : Atom) (ha : a ∈ suspects) :
    Models LP reports (interrupt a) ∧ ∀ b, interrupt a b = .glut ↔ b = a := by
  simp only [suspects, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  all_goals
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro b
      cases b <;> unfold LP <;> decide
    · rintro _ (rfl | rfl | rfl | rfl | rfl) <;> rfl
    · intro b
      cases b <;> simp [interrupt, Evidence.trueOnly, Evidence.falseOnly, Evidence.glut]

theorem choices : Alternatives reports suspects :=
  ⟨chain, fun a ha => ⟨interrupt a, isolated a ha⟩⟩

/-- The last two reports conditionally support a trip. The full chain
forces a disjunction of three clashes, without forcing any one of them.
Discovering that disjunction marks the line. Both semantic strategies
admit the signal-only conflict with no trip. -/
theorem withdrawal :
    Line reports [signal] (atom trip) ∧
    ¬Marked (fun _ => False) [signal] ∧
    Marked (fun e => e = suspects) [signal] ∧
    (∀ a, Unreliable (Forced reports) a ↔ a ∈ suspects) ∧
    ¬Follows reports (atom trip) ∧ ¬Consequence reports (atom trip) := by
  have m := isolated signal (by simp [suspects])
  have k := minimal_single m.1 m.2 chain
  refine ⟨either_line (.inr (.inr (.inr (.inr rfl)))) (.inr (.inr (.inr (.inl rfl)))),
    ?_, ?_, choices.risk, fun h => Bool.false_ne_true (h _ (choices.reliable k)),
    fun h => Bool.false_ne_true (h _ k)⟩
  · rintro ⟨_, _, _, h, _⟩
    exact h
  · refine ⟨signal, by simp, suspects, rfl, by simp [suspects], ?_⟩
    rintro _ rfl _
    exact List.Subset.refl _

end Chain

namespace Equipment
open Reports Fault Formula

/-- Extend the LPm equipment example. Either the sensor or the switch
failed, and the sensor did not. The battery gives a parallel argument for
the switch. The last report locates a contradiction on at least one route. -/
def logs : Premises Fault := fun f =>
  initial f ∨ f = disj (atom battery) (atom switch) ∨ f = neg (atom battery) ∨
    f = disj (clash sensor) (clash battery)

abbrev suspects := [sensor, battery]

theorem sensor_line : Line logs [sensor] (atom switch) :=
  either_line (.inl (.inl rfl)) (.inl (.inr rfl))

theorem battery_line : Line logs [battery] (atom switch) :=
  either_line (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))

theorem warning : Forced logs suspects := by
  intro v m
  rcases (holds_disj ..).mp (m.holds _ (.inr (.inr (.inr rfl)))) with h | h
  · exact ⟨sensor, by simp [suspects], (holds_clash _).mp h⟩
  · exact ⟨battery, by simp [suspects], (holds_clash _).mp h⟩

def localClash : Fault → Evidence
  | sensor => .glut
  | switch => .trueOnly
  | battery => .falseOnly

/-- Reuse the LPm battery witness. The other model puts the conflict on
the sensor instead. Both assignments also satisfy the new reports. -/
theorem battery_only :
    Models LP logs remote ∧ ∀ b, remote b = .glut ↔ b = battery := by
  refine ⟨⟨unrelated.1.model.admissible, ?_⟩, ?_⟩
  · rintro _ ((rfl | rfl) | rfl | rfl | rfl) <;> rfl
  · intro b
    cases b <;> simp [remote, Evidence.trueOnly, Evidence.falseOnly, Evidence.glut]

theorem sensor_only :
    Models LP logs localClash ∧ ∀ b, localClash b = .glut ↔ b = sensor := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b
    cases b <;> unfold LP <;> decide
  · rintro _ ((rfl | rfl) | rfl | rfl | rfl) <;> rfl
  · intro b
    cases b <;> simp [localClash, Evidence.trueOnly, Evidence.falseOnly, Evidence.glut]

theorem choices : Alternatives logs suspects := by
  refine ⟨warning, ?_⟩
  intro a ha
  simp only [suspects, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨localClash, sensor_only⟩
  · exact ⟨remote, battery_only⟩

/-- Simultaneous conflicts can leave the switch entirely in the clear. -/
def combined : Fault → Evidence
  | switch => .falseOnly
  | sensor | battery => .glut

theorem joint : Reliable logs combined := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b
    cases b <;> exact .inr rfl
  · rintro _ ((rfl | rfl) | rfl | rfl | rfl) <;> rfl
  · intro b g
    apply (choices.risk b).mpr
    cases b <;> simp_all [combined, suspects, Evidence.falseOnly, Evidence.glut]

/-- Either isolated conflict is minimal. A model falsifying the switch
claim must have both conflicts and can therefore shed one of them. -/
theorem two_routes :
    Minimal logs localClash ∧ Minimal logs remote ∧
    Reliable logs combined ∧ ¬Minimal logs combined ∧
    Consequence logs (atom switch) ∧ ¬Follows logs (atom switch) := by
  have yes : Consequence logs (atom switch) := by
    intro v m
    rcases sensor_line v m.model with h | ⟨a, ha, ga⟩
    · exact h
    rcases battery_line v m.model with h | ⟨b, hb, gb⟩
    · exact h
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hb
    have sub : Included remote v := by
      intro i g
      rwa [(battery_only.2 i).mp g]
    exact (Fault.noConfusion ((battery_only.2 sensor).mp
      (m.reverse battery_only.1 sub sensor ga)))
  exact ⟨minimal_single sensor_only.1 sensor_only.2 warning,
    minimal_single battery_only.1 battery_only.2 warning, joint,
    fun m => Bool.false_ne_true (yes _ m), yes, fun h => Bool.false_ne_true (h _ joint)⟩

/-- A further report says the battery failed. Alongside the earlier
denial this forces a conflict there. Keep this input fixed while the
record of inferred disjunctions grows. -/
def update : Premises Fault := fun f => logs f ∨ f = atom battery

theorem narrowed : Alternatives update [battery] := by
  refine ⟨?_, ?_⟩
  · intro v m
    exact ⟨battery, by simp, glut (m.holds _ (.inr rfl))
      (m.holds _ (.inl (.inr (.inr (.inl rfl)))))⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨remote, ⟨battery_only.1.admissible, ?_⟩, battery_only.2⟩
    rintro _ (h | rfl)
    · exact battery_only.1.holds _ h
    · rfl

def early (e : List Fault) := e = suspects
def later (e : List Fault) := early e ∨ e = [battery]

/-- Both stages contain only genuine consequences of the fixed input.
The initial warning about two routes ceases to be minimal when the
specific conflict is inferred. The battery route stays marked. -/
theorem rediscovery :
    Line update [sensor] (atom switch) ∧
    (∀ e, early e → later e) ∧ (∀ e, later e → Forced update e) ∧
    Marked early [sensor] ∧ ¬Marked later [sensor] ∧ Marked later [battery] ∧
    (∀ a, Unreliable later a ↔ Unreliable (Forced update) a) := by
  have key : ∀ a, Unreliable later a ↔ a ∈ [battery] := by
    apply least_record (Or.inr rfl)
    rintro e (h | rfl)
    · rw [show e = suspects from h]
      intro x hx
      rw [List.mem_singleton.mp hx]
      simp [suspects]
    · exact List.Subset.refl _
  refine ⟨either_line (.inl (.inl (.inl rfl))) (.inl (.inl (.inr rfl))),
    fun _ h => .inl h, ?_, ?_, ?_, ⟨battery, by simp, (key battery).mpr (by simp)⟩,
    fun a => (key a).trans (narrowed.risk a).symm⟩
  · rintro e (h | rfl)
    · rw [show e = suspects from h]
      exact fun v m => warning v ⟨m.admissible, fun f hf => m.holds f (.inl hf)⟩
    · exact narrowed.required
  · refine ⟨sensor, by simp, suspects, rfl, by simp [suspects], ?_⟩
    intro e he _
    rw [show e = suspects from he]
    exact List.Subset.refl _
  · rintro ⟨a, mem, risk⟩
    exact Fault.noConfusion ((List.mem_singleton.mp mem).symm.trans
      (List.mem_singleton.mp ((key a).mp risk)))

/-- Compare the two premise sets and the stage calculation. The old
reliable counterexample remains an LP model after the extra report.
The restored inference has a reliable witness as well. -/
theorem restored :
    ¬Follows logs (atom switch) ∧
    Reliable update remote ∧ Follows update (atom switch) ∧
    Consequence update (atom switch) ∧ Countermodel LP update (atom switch) combined := by
  obtain ⟨line, _, _, _, clear, _, risk⟩ := rediscovery
  have yes := line_sound line (by
    rintro ⟨a, mem, bad⟩
    exact clear ⟨a, mem, (risk a).mpr bad⟩)
  have good : Models LP update remote := by
    refine ⟨battery_only.1.admissible, ?_⟩
    rintro _ (h | rfl)
    · exact battery_only.1.holds _ h
    · rfl
  refine ⟨two_routes.2.2.2.2.2,
    narrowed.reliable (minimal_single good battery_only.2 narrowed.required),
    yes, narrowed.to_minimal yes, ⟨⟨joint.model.admissible, ?_⟩, Bool.false_ne_true⟩⟩
  rintro _ (h | rfl)
  · exact joint.model.holds _ h
  · rfl

end Equipment
end Philosophy.Logic.Studies.Adaptive
end
