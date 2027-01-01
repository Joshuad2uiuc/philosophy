module

public import Init

/-!
# What follows when the reports conflict?

We follow Priest, Tanaka and Weber, *Paraconsistent Logic*, §§3.1–3.3. A discussion
first pools assertions across a universal S5 cluster. We then compare Rescher and
Manor's weak and inevitable consequences with the minimum covers of Jennings and
Schotch. The alarm reports are a constructed example shared by the latter tests.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Discussion

namespace Cluster

variable {World : Type}

/-- Every participant can see every world in the cluster. A separate witness
may be used for each assertion. -/
def Said (p : World → Prop) : Prop := ∃ w, p w

/-- Jaśkowski's discussive conjunction, with possibility on the right. -/
def Together (p q : World → Prop) (w : World) : Prop := p w ∧ Said q

/-- Discussive implication puts possibility inside the antecedent. -/
def Conditional (p q : World → Prop) (w : World) : Prop := Said p → q w

/-- One participant says yes and another says no. Ordinary conjunction
at a single participant and an unrelated claim both lack witnesses. -/
theorem divided :
    let p := fun w : Bool => w = true
    let q := fun _ : Bool => False
    Said p ∧ Said (fun w => ¬ p w) ∧
    ¬ Said (fun w => p w ∧ ¬ p w) ∧ ¬ Said q := by
  refine ⟨⟨true, rfl⟩, ⟨false, Bool.false_ne_true⟩, ?_, ?_⟩
  · rintro ⟨_, yes, no⟩
    exact no yes
  · rintro ⟨_, h⟩
    exact h

/-- The left witness need only see a witness for the right assertion. -/
theorem discussive_adjunction (p q : World → Prop) :
    Said (Together p q) ↔ Said p ∧ Said q := by
  constructor
  · rintro ⟨w, hp, hq⟩
    exact ⟨⟨w, hp⟩, hq⟩
  · rintro ⟨⟨w, hp⟩, hq⟩
    exact ⟨w, hp, hq⟩

theorem detach {p q : World → Prop} (hp : Said p) (hi : Said (Conditional p q)) :
    Said q := by
  obtain ⟨w, h⟩ := hi
  exact ⟨w, h hp⟩

/-- A participant who rejects the antecedent can accept the material conditional
without accepting its consequent. The discussive conditional rules this out here. -/
theorem conditional_gap :
    let p := fun w : Bool => w = true
    let q := fun _ : Bool => False
    Said p ∧ Said (fun w => p w → q w) ∧ ¬ Said q ∧ ¬ Said (Conditional p q) := by
  refine ⟨⟨true, rfl⟩, ⟨false, Bool.false_ne_true⟩, ?_, ?_⟩
  · rintro ⟨_, h⟩
    exact h
  · intro h
    obtain ⟨_, impossible⟩ := detach (p := fun w => w = true) ⟨true, rfl⟩ h
    exact impossible

end Cluster

/-! ## Fragments of a premise set

Each index names one premise. A reading evaluates the premise in a classical
valuation. In the example all assignments of four independent bits are available.
Consistency and entailment refer to the same space of valuations throughout.
-/

variable {Index World : Type} (reading : Index → World → Prop)

def Models (part : Index → Prop) (w : World) : Prop :=
  ∀ i, part i → reading i w

def Consistent (part : Index → Prop) : Prop :=
  ∃ w, Models reading part w

def Entails (part : Index → Prop) (goal : World → Prop) : Prop :=
  ∀ w, Models reading part w → goal w

/-- Inclusion maximality. Any premise compatible with the fragment is already in it. -/
def Maximal (part : Index → Prop) : Prop :=
  Consistent reading part ∧
    ∀ i w, Models reading part w → reading i w → part i

def Weak (goal : World → Prop) : Prop :=
  ∃ part, Maximal reading part ∧ Entails reading part goal

def Inevitable (goal : World → Prop) : Prop :=
  ∀ part, Maximal reading part → Entails reading part goal

/-- Covering all indexed premises by n consistent cells. Overlap is allowed. -/
def Cover {n : Nat} (cells : Fin n → Index → Prop) : Prop :=
  (∀ k, Consistent reading (cells k)) ∧ ∀ i, ∃ k, cells k i

def Level (n : Nat) : Prop :=
  (∃ cells : Fin n → Index → Prop, Cover reading cells) ∧
    ∀ m (other : Fin m → Index → Prop), Cover reading other → n ≤ m

/-- Forcing for finite premise sets. Each minimum cover may use a different
cell. Where no finite consistent cover exists there is no level to check. -/
def Forces (goal : World → Prop) : Prop :=
  ∀ n, Level reading n → ∀ cells : Fin n → Index → Prop,
    Cover reading cells → ∃ k, Entails reading (cells k) goal

theorem level_unique {n m : Nat} (a : Level reading n) (b : Level reading m) : n = m := by
  obtain ⟨x, hx⟩ := a.1
  obtain ⟨y, hy⟩ := b.1
  exact Nat.le_antisymm (a.2 m y hy) (b.2 n x hx)

namespace Alarm

/-- Each report below is a single premise, including the two compound reports. -/
inductive Report where
  | sensor
  | rule
  | outage
  | weather
  deriving DecidableEq

structure State where
  online : Bool
  smoke : Bool
  alarm : Bool
  rain : Bool

def reports : Report → State → Prop
  | .sensor, s => s.online = true ∧ s.smoke = true
  | .rule, s => s.online = true ∧ (s.smoke = true → s.alarm = true)
  | .outage, s => s.online = false
  | .weather, s => s.rain = true

def live (i : Report) := i ≠ .outage

def down (i : Report) := i = .outage ∨ i = .weather

def ringing (s : State) := s.alarm = true

def wet (s : State) := s.rain = true

theorem live_maximal : Maximal reports live := by
  constructor
  · refine ⟨⟨true, true, true, true⟩, ?_⟩
    intro i
    cases i <;> simp [live, reports]
  · intro i s h hi
    intro e
    subst i
    exact Bool.false_ne_true (Eq.trans (Eq.symm hi) (h .sensor (by simp [live])).1)

theorem down_maximal : Maximal reports down := by
  constructor
  · refine ⟨⟨false, false, false, true⟩, ?_⟩
    intro i
    cases i <;> simp [down, reports]
  · intro i s h hi
    have off : s.online = false := h .outage (.inl rfl)
    cases i <;> simp [down, reports, off] at hi ⊢

theorem sensor_rule {part : Report → Prop} (a : part .sensor) (b : part .rule) :
    Entails reports part ringing :=
  fun _ h => (h .rule b).2 (h .sensor a).2

/-- The larger maximal fragment yields a conjunction by detachment and adjunction. -/
theorem alarm_and_rain : Weak reports (fun s => ringing s ∧ wet s) := by
  refine ⟨live, live_maximal, fun s h => ?_⟩
  exact ⟨sensor_rule (by simp [live]) (by simp [live]) s h, h .weather (by simp [live])⟩

/-- The smaller fragment is also maximal and admits a quiet alarm. -/
theorem outage_alternative :
    Weak reports (fun s => s.online = false ∧ wet s) ∧ ¬ Inevitable reports ringing := by
  constructor
  · exact ⟨down, down_maximal, fun _ h => ⟨h .outage (.inl rfl), h .weather (.inr rfl)⟩⟩
  · intro h
    have bad := h down down_maximal ⟨false, false, false, true⟩ (by
      intro i
      cases i <;> simp [down, reports])
    exact Bool.false_ne_true bad

/-- Each of the two conclusions has support, yet no consistent fragment can
establish them together. Alarm and outage are compatible as bare truth values. -/
theorem no_crossing :
    Weak reports ringing ∧ Weak reports (fun s => s.online = false) ∧
    ¬ Weak reports (fun s => ringing s ∧ s.online = false) := by
  refine ⟨⟨live, live_maximal, sensor_rule (by simp [live]) (by simp [live])⟩,
    ⟨down, down_maximal, fun _ h => h .outage (.inl rfl)⟩, ?_⟩
  rintro ⟨part, ⟨⟨s, h⟩, _⟩, entails⟩
  have off := (entails s h).2
  have quiet : Models reports part ⟨false, false, false, true⟩ := by
    intro i hi
    have holds := h i hi
    cases i <;> simp [reports, off] at holds ⊢
  exact Bool.false_ne_true (entails _ quiet).1

/-- Separate both online reports from the outage and put weather with the outage. -/
def splitReports (k : Fin 2) (i : Report) : Prop :=
  if k = 0 then i = .sensor ∨ i = .rule else down i

theorem split_cover : Cover reports splitReports := by
  constructor
  · intro k
    by_cases hk : k = 0
    · refine ⟨⟨true, true, true, false⟩, ?_⟩
      intro i
      cases i <;> simp [splitReports, hk, reports]
    · obtain ⟨s, hs⟩ := down_maximal.1
      exact ⟨s, fun i hi => hs i (by simpa [splitReports, hk] using hi)⟩
  · intro i
    cases i
    · exact ⟨0, .inl rfl⟩
    · exact ⟨0, .inr rfl⟩
    · exact ⟨1, .inl rfl⟩
    · exact ⟨1, .inr rfl⟩

theorem separate {n : Nat} {cells : Fin n → Report → Prop}
    (cover : Cover reports cells) {x y : Fin n} (off : cells x .outage)
    (on : cells y .sensor ∨ cells y .rule) : x ≠ y := by
  rintro rfl
  obtain ⟨s, h⟩ := cover.1 x
  have no : s.online = false := h .outage off
  have yes : s.online = true := on.elim (fun a => (h .sensor a).1) (fun b => (h .rule b).1)
  exact Bool.false_ne_true (no.symm.trans yes)

theorem two_cells : Level reports 2 := by
  refine ⟨⟨splitReports, split_cover⟩, ?_⟩
  intro m cells cover
  obtain ⟨i, hi⟩ := cover.2 .outage
  obtain ⟨j, hj⟩ := cover.2 .sensor
  have diff := separate cover hi (.inl hj)
  omega

/-- In every cover of size two, the outage leaves just one cell available
for each online premise. Detachment is therefore unavoidable in some cell. -/
theorem forced_alarm : Forces reports ringing := by
  intro n level cells cover
  have size := level_unique reports level two_cells
  obtain ⟨i, hi⟩ := cover.2 .outage
  obtain ⟨j, hj⟩ := cover.2 .sensor
  obtain ⟨k, hk⟩ := cover.2 .rule
  have ij := separate cover hi (.inl hj)
  have ik := separate cover hi (.inr hk)
  have eq : j = k := by omega
  subst k
  exact ⟨j, sensor_rule hj hk⟩

/-- Rain is forced too. One minimum cover separates it from the alarm,
so their conjunction is only a weak consequence. -/
theorem separated_weather :
    Forces reports wet ∧ ¬ Forces reports (fun s => ringing s ∧ wet s) := by
  constructor
  · intro _ _ _ cover
    obtain ⟨k, hk⟩ := cover.2 .weather
    exact ⟨k, fun _ h => h .weather hk⟩
  · intro h
    obtain ⟨k, both⟩ := h 2 two_cells splitReports split_cover
    by_cases hk : k = 0
    · have dry := both ⟨true, true, true, false⟩ (by
        intro i
        cases i <;> simp [splitReports, hk, reports])
      exact Bool.false_ne_true dry.2
    · have quiet := both ⟨false, false, false, true⟩ (by
        intro i
        cases i <;> simp [splitReports, hk, down, reports])
      exact Bool.false_ne_true quiet.1

/-- With one extra cell the two online premises can be separated as well.
Every cell in this larger cover admits a silent alarm. -/
theorem extra_cell :
    ∃ cells : Fin 3 → Report → Prop, Cover reports cells ∧
      ∀ k, ¬ Entails reports (cells k) ringing := by
  let cells : Fin 3 → Report → Prop := fun k i =>
    if k = 0 then i = .sensor else if k = 1 then i = .rule else down i
  let quiet : Fin 3 → State := fun k => ⟨k != 2, k == 0, false, true⟩
  have model : ∀ k, Models reports (cells k) (quiet k) := by
    intro k i
    have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl | rfl <;> cases i <;> simp [cells, down, reports, quiet] <;> decide
  refine ⟨cells, ⟨fun k => ⟨_, model k⟩, ?_⟩, fun k h => Bool.false_ne_true (h _ (model k))⟩
  intro i
  cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, .inl rfl⟩
  · exact ⟨2, .inr rfl⟩

end Alarm

end Philosophy.Logic.Studies.Discussion
