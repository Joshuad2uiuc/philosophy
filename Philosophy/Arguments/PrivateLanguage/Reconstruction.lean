module

public import Std

/-!
# Wittgenstein — Private language

Can a blood pressure reading show that a diarist was wrong to record the same sensation twice?
-/

@[expose] public section
namespace Philosophy.Arguments.PrivateLanguage

/-!
Wittgenstein, Investigations §§258–270.
Two separate questions. Does the initial occasion fix a way of grouping
episodes? Given such a grouping, can an entry be corrected from the record?
-/
namespace Reconstruction
variable {E D O : Type}

/-- A background practice supplies judgments of sameness to the original
sample on a set of episodes. Grant these judgments even if none were
available to the imagined diarist. -/
def FixedBy (sample : E) (trained : E → Prop) (x : E) : Prop :=
  ∀ r s : E → E → Prop, Equivalence r → Equivalence s →
    (∀ e, trained e → (r sample e ↔ s sample e)) → (r sample x ↔ s sample x)

def splitBy (c : E → Prop) (x y : E) := c x ↔ c y

theorem partition_law (c : E → Prop) : Equivalence (splitBy c) :=
  ⟨fun _ => Iff.rfl, fun h => Iff.symm h, fun h k => Iff.trans h k⟩

/-- Allow every equivalence relation. Agreement on all trained responses
forces agreement exactly on the sample and trained episodes. -/
theorem fixation_iff (sample : E) (trained : E → Prop) (x : E) :
    FixedBy sample trained x ↔ x = sample ∨ trained x := by
  constructor
  · intro fixed
    by_cases eq : x = sample
    · exact Or.inl eq
    refine Or.inr (Classical.byContradiction ?_)
    intro unseen
    let c := fun e => e = sample
    let d := fun e => e = sample ∨ e = x
    have same : ∀ e, trained e → (splitBy c sample e ↔ splitBy d sample e) := by
      intro e he
      constructor
      · intro h
        exact ⟨fun _ => Or.inl (h.mp rfl), fun _ => Or.inl rfl⟩
      · intro h
        exact ⟨fun _ => (h.mp (Or.inl rfl)).elim id
          (fun ex => False.elim (unseen (ex ▸ he))), fun _ => rfl⟩
    have coarser : splitBy d sample x :=
      ⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩
    have finer := (fixed _ _ (partition_law c) (partition_law d) same).mpr coarser
    exact eq (finer.mp rfl)
  · rintro (rfl | seen) r s er es agree
    · exact ⟨fun _ => es.refl _, fun _ => er.refl _⟩
    · exact agree x seen

/-- Pressure is recorded separately so we can grant even the extra
readings of §270 to the checker. A trace covers all dates at once. -/
structure Record (D : Type) where
  mark : D → Bool
  seems : D → Bool
  rise : D → Bool

structure Diary (D E : Type) where
  book : Record D
  episode : D → E

def Sincere (r : Record D) (first : D) :=
  r.mark first = true ∧ ∀ d, r.mark d = r.seems d

def Recurs (same : E → E → Prop) (first day : D) (h : Diary D E) :=
  same (h.episode first) (h.episode day)

def Right (same : E → E → Prop) (first day : D) (h : Diary D E) :=
  h.book.mark day = true ↔ Recurs same first day h

/-- If present seeming is itself the proposed rule, no sincere entry
can even in principle run afoul of that rule. -/
theorem seeming_rule (first : D) (r : Record D) (sincere : Sincere r first) (day : D) :
    r.mark day = true ↔ r.seems day = true := by
  rw [sincere.2 day]

/-- Even keeping the initial episode and every other episode fixed, a
record underdetermines the comparison on the selected later date. -/
def Unsettled (same : E → E → Prop) (first day : D) (h : Diary D E) :=
  ∃ yes no : Diary D E, yes.book = h.book ∧ no.book = h.book ∧
    (∀ t, t ≠ day → yes.episode t = h.episode t ∧ no.episode t = h.episode t) ∧
    Right same first day yes ∧ ¬ Right same first day no

theorem vary_one_day [DecidableEq D] (same : E → E → Prop) (law : Equivalence same)
    (first day : D) (later : day ≠ first) (h : Diary D E)
    (other : E) (diff : ¬ same (h.episode first) other) : Unsettled same first day h := by
  let change := fun e => { h with episode := fun t => if t = day then e else h.episode t }
  have justHere (e f : E) (t : D) (ne : t ≠ day) :
      (change e).episode t = h.episode t ∧ (change f).episode t = h.episode t :=
    ⟨ite_eq_right ne, ite_eq_right ne⟩
  have recurrence (e : E) : Recurs same first day (change e) ↔ same (h.episode first) e := by
    simp [Recurs, change, Ne.symm later]
  have yes := (recurrence _).mpr (law.refl (h.episode first))
  have no : ¬ Recurs same first day (change other) := fun h => diff ((recurrence _).mp h)
  by_cases mark : h.book.mark day = true
  · exact ⟨change (h.episode first), change other, rfl, rfl, justHere (h.episode first) other,
      ⟨fun _ => yes, fun _ => mark⟩, fun right => no (right.mp mark)⟩
  · exact ⟨change other, change (h.episode first), rfl, rfl, justHere other (h.episode first),
      ⟨fun m => False.elim (mark m), fun h => False.elim (no h)⟩,
      fun right => mark (right.mpr yes)⟩

/-- A test may abstain about any number of records. To count as a sound
correction it only has to flag one case, with no false alarms. -/
def CanFlag (allowed target : Diary D E → Prop) (view : Diary D E → O) :=
  ∃ alarm : O → Prop, (∃ h, allowed h ∧ alarm (view h)) ∧
    ∀ h, allowed h → alarm (view h) → ¬ target h

theorem flag_iff (allowed target : Diary D E → Prop) (view : Diary D E → O) :
    CanFlag allowed target view ↔
    ∃ h, allowed h ∧ ∀ k, allowed k → view k = view h → ¬ target k := by
  constructor
  · rintro ⟨alarm, ⟨h, ok, ring⟩, sound⟩
    exact ⟨h, ok, fun k hk eq => sound k hk (eq.symm ▸ ring)⟩
  · rintro ⟨h, ok, all⟩
    exact ⟨fun o => o = view h, ⟨h, ok, rfl⟩, all⟩

/-- The conclusion survives every restriction on the entire record,
and every deterministic rechecking of it. Restrictions connecting the
record to the episodes are not covered. -/
theorem no_correction [DecidableEq D] (same : E → E → Prop) (law : Equivalence same)
    (contrast : ∀ e, ∃ other, ¬ same e other) (first day : D) (later : day ≠ first)
    (permitted : Record D → Prop) (review : Record D → O) :
    ¬ CanFlag (fun h => permitted h.book) (Right same first day)
      (fun h => review h.book) := by
  intro h
  obtain ⟨case, ok, impossible⟩ := (flag_iff _ _ _).mp h
  obtain ⟨other, diff⟩ := contrast (case.episode first)
  obtain ⟨yes, _, eq, _, _, right, _⟩ := vary_one_day same law first day later case other diff
  exact impossible yes (eq.symm ▸ ok) (congrArg review eq) right

/-- §270. Every recurrence is accompanied by a pressure rise. This
direction leaves open rises on occasions with other sensations. -/
def Accompanies (same : E → E → Prop) (first : D) (h : Diary D E) :=
  ∀ d, Recurs same first d h → h.book.rise d = true

def PressureRight (d : D) (r : Record D) :=
  r.mark d = true ↔ r.rise d = true

def Alarm (d : D) (r : Record D) :=
  r.mark d = true ∧ r.rise d ≠ true

theorem alarm_sound {same : E → E → Prop} {first : D} {h : Diary D E}
    (link : Accompanies same first h) (day : D) (alarm : Alarm day h.book) :
    ¬ Right same first day h := fun right =>
  alarm.2 (link day (right.mp alarm.1))

/-- For a rise to license identification too, the reverse implication
must hold. Agreement of the two correctness judgments at any single
date is already equivalent to agreement of the underlying standards. -/
theorem pressure_iff (same : E → E → Prop) (first day : D) (h : Diary D E) :
    (PressureRight day h.book ↔ Right same first day h) ↔
    (h.book.rise day = true ↔ Recurs same first day h) := by
  unfold PressureRight Right
  constructor
  · intro eq
    by_cases marked : h.book.mark day = true
    · exact ⟨fun rise => (eq.mp ⟨fun _ => rise, fun _ => marked⟩).mp marked,
             fun same => (eq.mpr ⟨fun _ => same, fun _ => marked⟩).mp marked⟩
    · constructor
      · intro rise
        apply Classical.byContradiction
        intro diff
        have right := eq.mpr ⟨fun m => False.elim (marked m), fun h => False.elim (diff h)⟩
        exact marked (right.mpr rise)
      · intro recurs
        apply Classical.byContradiction
        intro flat
        have right := eq.mp ⟨fun m => False.elim (marked m), fun h => False.elim (flat h)⟩
        exact marked (right.mpr recurs)
  · exact fun eq => ⟨fun pp => Iff.trans pp eq, fun right => Iff.trans right eq.symm⟩

/-- Two entries, each marked S, each accompanied by a rise. -/
def twice : Record Bool := ⟨fun _ => true, fun _ => true, fun _ => true⟩
def sameTwice : Diary Bool Bool := ⟨twice, fun _ => false⟩
def switched : Diary Bool Bool := ⟨twice, id⟩
def flatSecond : Diary Bool Bool :=
  ⟨{ twice with rise := fun d => !d }, id⟩

theorem useful_sign :
    Sincere twice false ∧ (∀ d, PressureRight d twice) ∧
    sameTwice.book = switched.book ∧
    sameTwice.episode false = switched.episode false ∧
    Accompanies Eq false sameTwice ∧ Accompanies Eq false switched ∧
    Right Eq false true sameTwice ∧ ¬ Right Eq false true switched :=
  ⟨⟨rfl, fun _ => rfl⟩, fun _ => Iff.rfl, rfl, rfl,
    fun _ _ => rfl, fun _ _ => rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
    fun h => Bool.false_ne_true (h.mp rfl)⟩

/-- The same available evidence can support a limited but genuine
practice once a substantive link to recurrence is stipulated. -/
theorem occasional_correction :
    CanFlag (fun h : Diary Bool Bool => Sincere h.book false ∧ Accompanies Eq false h)
      (Right Eq false true) Diary.book ∧
    ¬ CanFlag (fun h : Diary Bool Bool => Sincere h.book false)
      (Right Eq false true) Diary.book := by
  constructor
  · refine ⟨Alarm true, ⟨flatSecond, ⟨⟨rfl, fun _ => rfl⟩, ?_⟩,
      rfl, Bool.false_ne_true⟩, fun _ h => alarm_sound h.2 true⟩
    intro d recurs
    change false = d at recurs
    subst d
    rfl
  · apply no_correction Eq ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
      _ false true (Ne.symm Bool.false_ne_true) (fun b => Sincere b false) id
    intro e
    exact ⟨!e, by cases e <;> decide⟩

/-- With the one-way link, even sincerity plus perfect agreement
between signs and readings does not yield a complete verdict function. -/
theorem no_total_check :
    ¬ ∃ check : Record Bool → Prop,
      ∀ h : Diary Bool Bool, Sincere h.book false → Accompanies Eq false h →
      (∀ d, PressureRight d h.book) → (check h.book ↔ Right Eq false true h) := by
  rintro ⟨check, perfect⟩
  obtain ⟨sincere, pressure, _, _, first, second, yes, no⟩ := useful_sign
  exact no ((perfect switched sincere second pressure).mp
    ((perfect sameTwice sincere first pressure).mpr yes))

/-- A rival practice of corroborating memories. These reports need not
be derivable from the book. A substantive error bound says they cannot
both be wrong about a given comparison. Either may fail on its own. -/
def Admissible (a b truth : Bool) := a = truth ∨ b = truth

def Settles (a b : Bool) := ∃ t, ∀ u, Admissible a b u → u = t

theorem corroboration_iff (a b : Bool) : Settles a b ↔ a = b := by
  constructor
  · rintro ⟨t, h⟩
    exact (h a (Or.inl rfl)).trans (h b (Or.inr rfl)).symm
  · rintro rfl
    exact ⟨a, fun _ h => h.elim Eq.symm Eq.symm⟩

theorem pair_can_correct (mark a b : Bool) :
    (∀ truth, Admissible a b truth → truth ≠ mark) ↔ a ≠ mark ∧ b ≠ mark := by
  constructor
  · exact fun h => ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
  · rintro ⟨ha, hb⟩ _ h rfl
    exact h.elim ha hb

theorem individually_fallible :
    (∀ a, ∃ b t, Admissible a b t ∧ a ≠ t) ∧
    (∀ b, ∃ a t, Admissible a b t ∧ b ≠ t) ∧
    (∀ t, Admissible t t t ∧ Settles t t) := by
  refine ⟨fun a => ⟨!a, !a, Or.inr rfl, ?_⟩, fun b => ⟨!b, !b, Or.inl rfl, ?_⟩,
    fun t => ⟨Or.inl rfl, (corroboration_iff t t).mpr rfl⟩⟩
  · cases a <;> decide
  · cases b <;> decide

end Reconstruction

end Philosophy.Arguments.PrivateLanguage
end
