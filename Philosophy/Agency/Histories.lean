module

public import Philosophy.Agency.Realization

/-!
# A criterion for the existence of projected branching

Following List (2014), §4, an alternative must agree on the whole past
through the given time. The admissible coarse paths are exactly images of
complete admissible physical paths. We cannot splice arbitrary fragments
of them together. The parameters allow repeated descriptions of a path.

The finite-horizon equivalence below is our generalization. We vary the
family of admissible histories while holding the state map and time fixed.
It requires no time-homogeneous transition rule. We then hold a particular
machine rule fixed and check its very different implication.
-/

@[expose] public section
namespace Philosophy.Agency.Histories

open Philosophy.Agency.Realization
open Philosophy.Arguments.ConsequenceArgument.Reconstruction
open Philosophy.Arguments.ConsequenceArgument.Reconstruction.Levels
open Philosophy.Arguments.MultipleRealizability.Reconstruction

variable {H X A : Type} {n : Nat}

abbrev Path (n : Nat) (X : Type) := Fin n → X

/-- A label indexes a lawful path. Distinct indices need not give
distinct paths. -/
def Lawful (run : H → Path n X) (path : Path n X) : Prop :=
  ∃ h, run h = path

def project (σ : X → A) (run : H → Path n X) (h : H) : Path n A :=
  σ ∘ run h

theorem lawful_projection (σ : X → A) (run : H → Path n X) (r : Path n A) :
    Lawful (project σ run) r ↔ ∃ p, Lawful run p ∧ σ ∘ p = r := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨run h, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩

def past (t : Fin n) (p : Path n X) : {s : Fin n // s ≤ t} → X :=
  fun s => p s.val

def Deterministic (run : H → Path n X) : Prop :=
  ∀ (t : Fin n) (h k : H), past t (run h) = past t (run k) → run h = run k

/-- World propositions range over complete paths. The law proposition
restricts them to the supplied family. -/
theorem deterministic_iff (run : H → Path n X) :
    Deterministic run ↔
    ∀ t h, DeterminismAt (run h) (fun p => past t p = past t (run h)) (Lawful run) := by
  simp only [determinism_iff_unique]
  constructor
  · rintro d t h _ e ⟨k, rfl⟩
    exact d t k h e
  · intro d t h k e
    exact d t k (run h) e ⟨h, rfl⟩

/-- The same prefix admits two different complete paths. -/
def Split (run : H → Path n X) (t : Fin n) : Prop :=
  ∃ h k, past t (run h) = past t (run k) ∧ run h ≠ run k

def Possible (run : H → Path n X) (t : Fin n) (h : H) (p : Path n X → Prop) : Prop :=
  ∃ k, past t (run k) = past t (run h) ∧ p (run k)

/-- A two-sided possibility for a specified action at this history. -/
def Alternatives (run : H → Path n X) (t : Fin n) (h : H) (p : Path n X → Prop) : Prop :=
  Possible run t h p ∧ Possible run t h (fun r => ¬p r)

theorem split_of_alternatives {run : H → Path n X} {t : Fin n}
    {h : H} {p : Path n X → Prop} (both : Alternatives run t h p) : Split run t := by
  obtain ⟨⟨i, hi, yes⟩, j, hj, no⟩ := both
  exact ⟨i, j, hi.trans hj.symm, fun e => no (e ▸ yes)⟩

/-- A split has a simple separating event at a strictly later time.
Interpreting an event as an action requires an additional premise. -/
theorem split_iff_later_event (run : H → Path n X) (t : Fin n) :
    Split run t ↔
      ∃ h s x, t < s ∧ Alternatives run t h (fun r => r s = x) := by
  constructor
  · rintro ⟨h, k, same, diff⟩
    have later : ∃ s, t < s ∧ run h s ≠ run k s := by
      apply Classical.byContradiction
      intro no
      apply diff
      funext s
      by_cases early : s ≤ t
      · exact congrFun same ⟨s, early⟩
      · exact Classical.byContradiction fun ne => no ⟨s, Fin.not_le.mp early, ne⟩
    obtain ⟨s, lt, ne⟩ := later
    exact ⟨h, s, run h s, lt, ⟨h, rfl, rfl⟩, k, same.symm, Ne.symm ne⟩
  · rintro ⟨_, _, _, _, both⟩
    exact split_of_alternatives both

/-- Every possible physical prefix allows only one projected history
under determinism. Its projected prefix can allow more. The earlier
transfer criterion identifies exactly when this discrepancy matters. -/
theorem transfer_iff_no_split (σ : X → A) (run : H → Path n X)
    (d : Deterministic run) (t : Fin n) :
    (∀ h (p : Path n A → Prop),
      Necessary (past t ∘ run) h (fun k => p (project σ run k)) →
      Necessary (past t ∘ project σ run) h (fun k => p (project σ run k))) ↔
    ¬Split (project σ run) t := by
  simp only [transfer_iff_realizable]
  constructor
  · rintro transfer ⟨h, k, same, diff⟩
    obtain ⟨j, phys, eq⟩ := transfer k h same
    exact diff (eq.symm.trans (congrArg (fun r => σ ∘ r) (d t j k phys)))
  · intro unsplit h k same
    refine ⟨h, rfl, ?_⟩
    exact Classical.byContradiction fun ne => unsplit ⟨h, k, same.symm, ne⟩

/-- With one state map fixed, is there *some* deterministic family of
admissible histories displaying a split at t? -/
def CanSplit (σ : X → A) (t : Fin n) : Prop :=
  ∃ (I : Type) (run : I → Path n X), Deterministic run ∧ Split (project σ run) t

/-- Two paths agree in projection through t. Their distinct physical
starting states make the family deterministic. After t their projected
states differ. No freedom to choose between the paths is postulated. -/
theorem construct_split (σ : X → A) (t : Fin n) (many : Multiple σ)
    (out : Varies σ) (later : ∃ s, t < s) : CanSplit σ t := by
  obtain ⟨a, b, ne, same⟩ := many
  obtain ⟨u, v, diff⟩ := out
  obtain ⟨s, hs⟩ := later
  let run : Bool → Path n X := fun i j =>
    if j ≤ t then (if i then b else a) else (if i then v else u)
  refine ⟨Bool, run, ?_, false, true, ?_, ?_⟩
  · intro r h k e
    let first : Fin n := ⟨0, Nat.zero_lt_of_lt t.isLt⟩
    have atStart := congrFun e ⟨first, Nat.zero_le _⟩
    change run h first = run k first at atStart
    have start : first ≤ t := Nat.zero_le _
    cases h <;> cases k <;> simp [run, start, ne, Ne.symm ne] at atStart ⊢
  · funext j
    simp [past, project, run, j.property, same]
  · intro eq
    have bad := congrFun eq s
    simp [project, run, Fin.not_le.mpr hs, diff] at bad

theorem can_split_iff (σ : X → A) (t : Fin n) :
    CanSplit σ t ↔ Multiple σ ∧ Varies σ ∧ ∃ s, t < s := by
  refine ⟨?_, fun h => construct_split σ t h.1 h.2.1 h.2.2⟩
  rintro ⟨I, run, det, i, j, same, diff⟩
  have physical : past t (run i) ≠ past t (run j) :=
    fun e => diff (congrArg (fun r => σ ∘ r) (det t i j e))
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro no
    apply physical
    funext r
    exact Classical.byContradiction fun ne =>
      no ⟨run i r.val, run j r.val, ne, congrFun same r⟩
  · apply Classical.byContradiction
    intro no
    apply diff
    funext s
    exact Classical.byContradiction fun ne => no ⟨run i s, run j s, ne⟩
  · apply Classical.byContradiction
    intro no
    apply diff
    funext s
    exact congrFun same ⟨s, Nat.le_of_not_gt (fun h => no ⟨s, h⟩)⟩

/-- A constant view of two states has several realizers and no split. -/
theorem one_label (t : Fin n) :
    Multiple (fun _ : Bool => ()) ∧ ¬CanSplit (fun _ : Bool => ()) t := by
  refine ⟨⟨false, true, Bool.false_ne_true, rfl⟩, fun h => ?_⟩
  obtain ⟨_, _, ne⟩ := ((can_split_iff _ _).mp h).2.1
  exact ne rfl

namespace FixedInput

/-- The input stream is common to the two realizers being compared. -/
def state (u : Nat → Input) (x : Physical) : Nat → Physical
  | 0 => x
  | k+1 => update (state u x k) (u k)

def paths (n : Nat) (u : Nat → Input) (x : Physical) : Path n Physical :=
  fun s => state u x s.val

theorem same_role (u : Nat → Input) (x y : Physical) (e : readRole x = readRole y)
    (s : Nat) : readRole (state u x s) = readRole (state u y s) := by
  induction s with
  | zero => exact e
  | succ s ih =>
    rw [state, state, (realizes ..).1, (realizes ..).1, ih]

/-- The same role map permits branching under a different choice of histories.
With the inherited dynamics and a common input stream, even the entire
projected path is fixed by its first role. -/
theorem role_handoff (t : Fin n) (later : ∃ s, t < s) (u : Nat → Input) :
    CanSplit readRole t ∧
    Deterministic (paths n u) ∧ Deterministic (project readRole (paths n u)) := by
  refine ⟨construct_split _ t Machine.multiple_role Machine.different_roles later, ?_, ?_⟩
  · intro r x y same
    have e : x = y := congrFun same ⟨⟨0, Nat.zero_lt_of_lt r.isLt⟩, Nat.zero_le _⟩
    exact congrArg (paths n u) e
  · intro r x y same
    have e : readRole x = readRole y :=
      congrFun same ⟨⟨0, Nat.zero_lt_of_lt r.isLt⟩, Nat.zero_le _⟩
    funext s
    exact same_role u x y e s.val

/-- Use the earlier failure of a single fine physical correlate directly.
For the alarm, both an active and an inactive state are realized. -/
theorem alarm_handoff (t : Fin n) (later : ∃ s, t < s) : CanSplit Machine.alarm t := by
  obtain ⟨⟨x, _, on, _⟩, ⟨y, _, off, _⟩, _⟩ := behavior_dissociates
  apply construct_split _ t Machine.multiple_alarm _ later
  exact ⟨x, y, fun e => off (e.symm.trans on)⟩

/-- A positive consequence for the inherited alarm view. Some other
lawful family can fix every physical future while leaving a subsequent
alarm unsettled. The existential need not preserve the machine update. -/
theorem alternative_alarm (t : Fin n) (later : ∃ s, t < s) :
    ∃ (I : Type) (run : I → Path n Physical), Deterministic run ∧
      ∃ h s x, t < s ∧ Alternatives (project Machine.alarm run) t h (fun r => r s = x) := by
  obtain ⟨I, run, det, split⟩ := alarm_handoff t later
  exact ⟨I, run, det, (split_iff_later_event _ _).mp split⟩

/-- The inherited update reads the damage input into the next alarm.
The initial design, alarm and memory can all differ. -/
theorem next_alarm (u : Nat → Input) (x : Physical) (k : Nat) :
    Machine.alarm (state u x (k+1)) = (u k).damage :=
  congrArg Role.alarm (realizes (state u x k) (u k)).1

/-- Keep the projection from `alternative_alarm` and restrict the paths to
the inherited update with one common input stream. Only the first alarm
can depend on the initial state. -/
theorem alarm_control (n : Nat) (u : Nat → Input) :
    Deterministic (project Machine.alarm (paths n u)) := by
  intro t x y same
  have initial : Machine.alarm x = Machine.alarm y :=
    congrFun same ⟨⟨0, Nat.zero_lt_of_lt t.isLt⟩, Nat.zero_le _⟩
  funext s
  change Machine.alarm (state u x s.val) = Machine.alarm (state u y s.val)
  cases s.val with
  | zero => exact initial
  | succ k => exact (next_alarm u x k).trans (next_alarm u y k).symm

theorem no_alarm_split (u : Nat → Input) (t : Fin n) :
    ¬Split (project Machine.alarm (paths n u)) t := by
  rintro ⟨x, y, same, diff⟩
  exact diff (alarm_control n u t x y same)

end FixedInput

end Philosophy.Agency.Histories
end
