module

public import Std

/-!
# Fricker — Testimonial injustice

Could a hearer still accept a witness’s testimony while prejudice denies the witness some of
the recognition due?
-/

@[expose] public section
namespace Philosophy.Arguments.TestimonialInjustice

namespace Reconstruction

/-- A single episode. Scores are ordinal. Only the first three are observations
about what the hearer gives or would give. Suppress the targeted prejudice in
'repaired' and the whole package of distortions in 'clean'. -/
structure Episode where
  actual : Nat
  repaired : Nat
  clean : Nat
  due : Nat

def LocalDrop (e : Episode) : Prop := e.actual < e.repaired
def NetDrop (e : Episode) : Prop := e.actual < e.clean
def Deficit (e : Episode) : Prop := e.actual < e.due

/-- Comparison across possible actual scores forces calibration. -/
theorem calibration (clean due : Nat) :
    (∀ n, n < clean ↔ n < due) ↔ clean = due := by
  constructor
  · intro h
    have h₁ := h clean
    have h₂ := h due
    omega
  · intro h
    simp [h]

/-- A clean evaluation gives evidential credit. Other biases left after
the targeted repair may inflate it. -/
theorem calibrated (e : Episode) (h : e.clean = e.due) (hp : e.clean ≤ e.repaired) :
    (NetDrop e ↔ Deficit e) ∧ (Deficit e → LocalDrop e) := by
  unfold NetDrop Deficit LocalDrop
  omega

/-- A role specifies what is owed as treatment of a source at each rating.
Examples include taking a report seriously or treating it as evidence.
An entitlement must be absent in the response and restored by repair. -/
def Withheld {Act : Type} (q : Nat → Act → Prop) (e : Episode) : Prop :=
  ∃ a, q e.due a ∧ q e.repaired a ∧ ¬ q e.actual a

def Nested {Act : Type} (q : Nat → Act → Prop) : Prop :=
  ∀ i j, i ≤ j → ∀ a, q i a → q j a

def Sensitive {Act : Type} (q : Nat → Act → Prop) : Prop :=
  ∀ i j, i < j → ∃ a, q j a ∧ ¬ q i a

theorem bounds {Act : Type} (q : Nat → Act → Prop) (mono : Nested q)
    (e : Episode) (loss : Withheld q e) :
    Deficit e ∧ LocalDrop e := by
  obtain ⟨a, hd, hr, ha⟩ := loss
  exact ⟨Nat.lt_of_not_ge (fun h => ha (mono _ _ h a hd)),
         Nat.lt_of_not_ge (fun h => ha (mono _ _ h a hr))⟩

/-- A rating drop in both comparisons must affect a common token of standing
exactly when the profiles are nested and distinguish every pair of grades. -/
theorem recognition_iff {Act : Type} (q : Nat → Act → Prop) :
    (∀ e, Withheld q e ↔ Deficit e ∧ LocalDrop e) ↔ Nested q ∧ Sensitive q := by
  constructor
  · intro h
    constructor
    · intro i j hij a hia
      apply Classical.byContradiction
      intro hja
      have hd : Deficit ⟨j, i, i, i⟩ :=
        ((h ⟨j, i, i, i⟩).mp ⟨a, hia, hia, hja⟩).1
      exact Nat.not_lt_of_ge hij hd
    · intro i j hij
      obtain ⟨a, hd, _, ha⟩ := (h ⟨i, j, j, j⟩).mpr ⟨hij, hij⟩
      exact ⟨a, hd, ha⟩
  · rintro ⟨mono, sen⟩ e
    refine ⟨bounds q mono e, ?_⟩
    rintro ⟨hd, hr⟩
    rcases Nat.le_total e.due e.repaired with h|h
    · obtain ⟨a, hda, ha⟩ := sen _ _ hd
      exact ⟨a, hda, mono _ _ h a hda, ha⟩
    · obtain ⟨a, hra, ha⟩ := sen _ _ hr
      exact ⟨a, mono _ _ h a hra, hra, ha⟩

/-- An ethical bridge. G marks cases where the suppressed factor qualifies
as identity prejudice. W is a separate judgment of wronging as an informant. -/
def Respect {Act : Type} (q : Nat → Act → Prop) (G W : Episode → Prop) : Prop :=
  ∀ e a, G e → q e.due a → ¬q e.actual a → q e.repaired a → W e

theorem central_case {Act : Type} (q : Nat → Act → Prop)
    (G W : Episode → Prop) (bridge : Respect q G W)
    (mono : Nested q) (sen : Sensitive q)
    (e : Episode) (bad : G e) (defi : Deficit e) (drop : LocalDrop e) : W e := by
  obtain ⟨a, hd, hr, ha⟩ := ((recognition_iff q).mpr ⟨mono, sen⟩ e).mpr ⟨defi, drop⟩
  exact bridge e a bad hd ha hr

def degree (n t : Nat) : Prop := t ≤ n

theorem full_standing : Nested degree ∧ Sensitive degree := by
  constructor
  · intro i j h t ht
    exact Nat.le_trans ht h
  · intro i j h
    exact ⟨j, Nat.le_refl _, Nat.not_le_of_gt h⟩

/-- Whether the hearer has a duty to this speaker is judged separately. -/
def restricted (obligation : Prop) (n t : Nat) : Prop := obligation ∧ degree n t

theorem role_iff (obligation : Prop) (e : Episode) :
    Withheld (restricted obligation) e ↔ obligation ∧ Deficit e ∧ LocalDrop e := by
  rw [← (recognition_iff degree).mpr full_standing e]
  constructor
  · rintro ⟨t, ⟨h, ht⟩, ⟨_, hr⟩, ha⟩
    exact ⟨h, t, ht, hr, fun hta => ha ⟨h, hta⟩⟩
  · rintro ⟨h, t, hd, hr, ha⟩
    exact ⟨t, ⟨h, hd⟩, ⟨h, hr⟩, fun hat => ha hat.2⟩

/-- The two hearers rate alike. Neither crosses the action threshold.
A role-specific duty distinguishes them. -/
def report : Episode := ⟨1, 3, 3, 3⟩

theorem same_ratings :
    Withheld (restricted True) report ∧
    ¬ Withheld (restricted False) report ∧
    ¬ degree report.actual 4 ∧ ¬ degree report.repaired 4 := by
  simp [role_iff, Deficit, LocalDrop, degree, report]

theorem bridge_independent :
    Withheld degree report ∧
    Respect degree (fun _ => True) (Withheld degree) ∧
    ¬ Respect degree (fun _ => True) (fun _ => False) := by
  refine ⟨⟨2, by simp [degree, report], by simp [degree, report], by simp [degree, report]⟩, ?_, ?_⟩
  · exact fun _ a _ hd ha hr => ⟨a, hd, hr, ha⟩
  · intro h
    exact h report 2 trivial (by simp [degree, report]) (by simp [degree, report]) (by simp [degree, report])

/-- A local disadvantage can be masked by a second, favorable distortion.
Any classifier reading only actual, clean and due misses a distinction. -/
theorem compensation :
    ¬ ∃ judge : Nat → Nat → Nat → Prop,
       ∀ e : Episode, e.clean = e.due → e.clean ≤ e.repaired →
       (judge e.actual e.clean e.due ↔ LocalDrop e) := by
  rintro ⟨judge, h⟩
  have same : judge 2 2 2 := (h ⟨2, 3, 2, 2⟩ rfl (by decide)).mpr (by simp [LocalDrop])
  have impossible : 2 < 2 := (h ⟨2, 2, 2, 2⟩ rfl (by decide)).mp same
  exact Nat.lt_irrefl _ impossible

/-- Explore any ordered finite removal of several factors. If the entire
package depresses the rating across a threshold, some step restores it.
No monotonicity of intermediate ratings is needed. -/
theorem repair_path {Factor : Type} (score : List Factor → Nat)
    (xs : List Factor) (t : Nat) (down : score xs < t) (up : t ≤ score []) :
    ∃ before x after, xs = before ++ x :: after ∧
      score (x :: after) < t ∧ t ≤ score after := by
  induction xs with
  | nil => omega
  | cons a xs ih =>
    by_cases h : t ≤ score xs
    · exact ⟨[], a, xs, rfl, down, h⟩
    · obtain ⟨pre, x, post, eq, low, high⟩ := ih (Nat.lt_of_not_ge h)
      exact ⟨a :: pre, x, post, by rw [eq]; rfl, low, high⟩

def blocked (xs : List Bool) : Nat := if xs.isEmpty then 3 else 1

theorem redundant_prejudice :
    blocked [true, false] < blocked [] ∧
    (∀ b, blocked [b] = blocked [true, false]) ∧
    ¬ LocalDrop ⟨1, 1, 3, 3⟩ ∧ Deficit ⟨1, 1, 3, 3⟩ := by
  simp [blocked, LocalDrop, Deficit]

/- What if the hearer is assessed only by finitely many distinct responses? -/
open Classical in
noncomputable def tally {A : Type} (q : Nat → A → Prop) (i : Nat) : List A → Nat
  | [] => 0
  | a :: as => (if q i a then 1 else 0) + tally q i as

theorem tally_bound {A : Type} (q : Nat → A → Prop) (i : Nat) (xs : List A) :
    tally q i xs ≤ xs.length := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    by_cases h : q i a <;> simp [tally, h] <;> omega

theorem tally_step {A : Type} (q : Nat → A → Prop) (mono : Nested q)
    (i j : Nat) (ij : i ≤ j) (xs : List A) :
    tally q i xs ≤ tally q j xs ∧
    ((∃ a ∈ xs, q j a ∧ ¬ q i a) → tally q i xs < tally q j xs) := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    have h₁ := ih.1
    have h₂ : (∃ b ∈ a :: xs, q j b ∧ ¬ q i b) →
        (q j a ∧ ¬ q i a) ∨ tally q i xs < tally q j xs := by
      rintro ⟨b, hb, hj, hi⟩
      rcases List.mem_cons.mp hb with rfl|hm
      · exact Or.inl ⟨hj, hi⟩
      · exact Or.inr (ih.2 ⟨b, hm, hj, hi⟩)
    simp only [tally]
    by_cases ha : q i a
    · have hb := mono i j ij a ha
      simp only [ite_eq_left ha, ite_eq_left hb]
      constructor
      · omega
      · intro h
        have := (h₂ h).resolve_left (fun p => p.2 ha)
        omega
    · by_cases hb : q j a
      · simp only [ite_eq_right ha, ite_eq_left hb]
        omega
      · simp only [ite_eq_right ha, ite_eq_right hb]
        constructor
        · omega
        · intro h
          have := (h₂ h).resolve_left (fun p => hb p.1)
          omega

theorem finite_limit {A : Type} (q : Nat → A → Prop)
    (xs : List A) (cover : ∀ a, a ∈ xs) :
    ¬ (∀ e, Withheld q e ↔ Deficit e ∧ LocalDrop e) := by
  intro h
  obtain ⟨mono, sen⟩ := (recognition_iff q).mp h
  have bound (i : Nat) : i ≤ tally q i xs := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨a, ha, hn⟩ := sen i (i + 1) (Nat.lt_succ_self _)
      have hi := (tally_step q mono i (i + 1) (Nat.le_succ _) xs).2 ⟨a, cover a, ha, hn⟩
      omega
  have lo := bound (xs.length + 1)
  have hi := tally_bound q (xs.length + 1) xs
  omega

end Reconstruction

end Philosophy.Arguments.TestimonialInjustice
end
