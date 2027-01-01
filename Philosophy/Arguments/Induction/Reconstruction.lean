module

public import Std

/-!
# Hume — Induction

Does predicting that the next loaf will nourish me require settling whether every later loaf
will?
-/

@[expose] public section
namespace Philosophy.Arguments.Induction

/-!
# Reconstruction on the foundation of experimental inference

An argument has overt premises and a list of the rules it uses. Certifying an
argument is a separate task. In the strict reading every license must in turn
have a well-founded certificate. All interpretation-specific assumptions are
parameters of the results or definitions of the examples.
-/

namespace Reconstruction

abbrev Claim (W : Type) := W → Prop
variable {W : Type}

def Entails (p q : Claim W) : Prop := ∀ w, p w → q w

def With (p q : Claim W) : Claim W := fun w => p w ∧ q w

/-- The license of a rule is separated from the claim used as its premise.
No truth preservation constraint is imposed on these rules. -/
structure Scheme (W : Type) where
  Rule : Type
  input : Rule → Claim W
  output : Rule → Claim W
  license : Rule → Claim W

variable {s : Scheme W} {e p q u : Claim W}

/-- Finite argument trees from one evidence bundle. The consequence rule
allows *all* semantic entailments, even ones too complex to find effectively. -/
inductive Raw (s : Scheme W) (e : Claim W) : Claim W → Type where
  | given : Raw s e e
  | deduce {p q : Claim W} (a : Raw s e p) (f : Entails p q) : Raw s e q
  | both {p q : Claim W} (a : Raw s e p) (b : Raw s e q) : Raw s e (With p q)
  | project (r : s.Rule) (a : Raw s e (s.input r)) : Raw s e (s.output r)

def Raw.uses : {q : Claim W} → Raw s e q → List s.Rule
  | _, .given => []
  | _, .deduce a _ => a.uses
  | _, .both a b => a.uses ++ b.uses
  | _, .project r a => r :: a.uses

/-- Any conclusion that goes beyond the evidence has a first genuinely
expansive step on some branch. This includes a deduction from several
intermediate projections, regardless of the final inference. -/
theorem Raw.first_jump (a : Raw s e q) (gap : ¬ Entails e q) :
    ∃ r ∈ a.uses, Entails e (s.input r) ∧ ¬ Entails e (s.output r) := by
  induction a with
  | given => exact False.elim (gap fun _ h => h)
  | deduce a f ih =>
    exact ih fun hp => gap fun w hw => f w (hp w hw)
  | @both x _ a b ia ib =>
    by_cases ha : Entails e x
    · obtain ⟨r, hmem, h⟩ := ib fun hb => gap fun w hw => ⟨ha w hw, hb w hw⟩
      exact ⟨r, List.mem_append.mpr (Or.inr hmem), h⟩
    · obtain ⟨r, hmem, h⟩ := ia ha
      exact ⟨r, List.mem_append.mpr (Or.inl hmem), h⟩
  | project r a ih =>
    by_cases hi : Entails e (s.input r)
    · exact ⟨r, List.mem_cons_self, hi, gap⟩
    · obtain ⟨t, ht, h⟩ := ih hi
      exact ⟨t, List.mem_cons_of_mem _ ht, h⟩

def Demonstrated (s : Scheme W) (e q : Claim W) : Prop :=
  ∃ a : Raw s e q, a.uses = []

/-- Soundness and completeness for the deliberately generous demonstrative
fragment. An actual argument for a contingent experimental conclusion faces
at least the same obstacle as this stronger fragment. -/
theorem demonstration_iff : Demonstrated s e q ↔ Entails e q := by
  constructor
  · rintro ⟨a, ha⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨r, hr, _⟩ := a.first_jump hn
    simp [ha] at hr
  · intro h
    exact ⟨.deduce .given h, rfl⟩

/-- A certificate discharges the license of every rule occurrence by a
strictly smaller certificate. The raw tree itself need not mention a license
as an ordinary premise. -/
inductive Ground (s : Scheme W) (e : Claim W) : Claim W → Prop where
  | certify {q : Claim W} (a : Raw s e q)
      (children : ∀ r ∈ a.uses, Ground s e (s.license r)) : Ground s e q

theorem Ground.of_entails (h : Entails e p) : Ground s e p :=
  .certify (.deduce .given h) (by simp [Raw.uses])

theorem Ground.map (g : Ground s e p) (f : Entails (With e p) q) :
    Ground s e q := by
  cases g with
  | certify a ha => exact .certify (.deduce (.both .given a) f) ha

theorem Ground.pair (gp : Ground s e p) (gq : Ground s e q) :
    Ground s e (With p q) := by
  cases gp with
  | certify a ha =>
    cases gq with
    | certify b hb =>
      refine .certify (.both a b) ?_
      intro r hr
      exact (List.mem_append.mp hr).elim (ha r) (hb r)

theorem Ground.project (r : s.Rule) (i : Ground s e (s.input r))
    (l : Ground s e (s.license r)) : Ground s e (s.output r) := by
  cases i with
  | certify a ha =>
    refine .certify (.project r a) ?_
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · rw [h]
      exact l
    · exact ha t h

/-- An exact test for when requiring certificates adds nothing to semantic
deduction. The criterion checks only single rules with evidence-supported
inputs and licenses, yet covers arbitrary mixed derivations and cycles. -/
theorem no_amplification_iff :
    (∀ p, Ground s e p ↔ Entails e p) ↔
    (∀ r : s.Rule, Entails e (s.input r) → Entails e (s.license r) →
      Entails e (s.output r)) := by
  constructor
  · intro h r hi hl
    exact (h _).mp (.project r (.of_entails hi) (.of_entails hl))
  · intro closed p
    refine ⟨?_, Ground.of_entails⟩
    intro g
    induction g with
    | certify a _ ih =>
      apply Classical.byContradiction
      intro hn
      obtain ⟨r, hr, hi, ho⟩ := a.first_jump hn
      exact ho (closed r hi (ih r hr))

/-- A supporting presupposition may be a consequence of the license in the
presence of the evidence. It need not be syntactically the license itself. -/
def Needs (a : Raw s e p) (u : Claim W) : Prop :=
  ∃ r ∈ a.uses, Entails (With e (s.license r)) u

def Presupposes (s : Scheme W) (e p u : Claim W) : Prop :=
  ∀ a : Raw s e p, Needs a u

/-- Hume's dependence assumption applied only to projections that leave
the deductive closure of the evidence for the first time. -/
def CommonLicense (s : Scheme W) (e u : Claim W) : Prop :=
  ∀ r : s.Rule, Entails e (s.input r) → ¬ Entails e (s.output r) →
    Entails (With e (s.license r)) u

theorem first_jump_needs (common : CommonLicense s e u)
    (gap : ¬ Entails e p) : Presupposes s e p u := by
  intro a
  obtain ⟨r, hr, hi, ho⟩ := a.first_jump gap
  exact ⟨r, hr, common r hi ho⟩

/-- Non-circularity from the structure of certificates. If *every* tree
for u depends on u, no grounded claim can suffice for u with the evidence.
The induction descends through licenses, even when they differ from u. -/
theorem noncircular (d : Presupposes s e u u) (g : Ground s e p) :
    ¬ Entails (With e p) u := by
  induction g with
  | certify a _ ih =>
    intro f
    obtain ⟨r, hr, h⟩ := d (.deduce (.both .given a) f)
    exact ih r hr h

/-- If even a possible change defeats demonstration, and *probable* trees
for the principle presuppose it, there is no well-founded argument for it.
The two cases classify the whole tree, including mixed arguments. -/
theorem dilemma (change : ∃ w, e w ∧ ¬ u w)
    (probable : ∀ a : Raw s e u, a.uses ≠ [] → Needs a u) :
    ¬ Ground s e u := by
  have dep : Presupposes s e u u := by
    intro a
    by_cases ha : a.uses = []
    · obtain ⟨w, hw, hu⟩ := change
      exact False.elim (hu (demonstration_iff.mp ⟨a, ha⟩ w hw))
    · exact probable a ha
  intro g
  exact noncircular dep g fun _ h => h.2

/-- From the failure to ground the common principle to the failure to
ground a particular inference, for a specified dependence relation. -/
theorem dependent_step (d : Presupposes s e p u) (blocked : ¬ Ground s e u) :
    ¬ Ground s e p := by
  intro gp
  cases gp with
  | certify a sub =>
    obtain ⟨r, hr, h⟩ := d a
    exact blocked ((sub r hr).map h)

/-- The *normative* conclusion requires an additional bridge. -/
theorem normative (justified : Claim W → Prop)
    (bridge : ∀ q, justified q → Ground s e q) (blocked : ¬ Ground s e p) :
    ¬ justified p := fun j => blocked (bridge p j)

/-- General corollary for any target and any intervening rules. -/
theorem hume (common : CommonLicense s e u) (change : ∃ w, e w ∧ ¬ u w)
    (gap : ¬ Entails e p) : ¬ Ground s e u ∧ ¬ Ground s e p := by
  have gapU : ¬ Entails e u := by
    obtain ⟨w, hw, hu⟩ := change
    exact fun ent => hu (ent w hw)
  have noU := dilemma (s := s) change fun a _ => first_jump_needs common gapU a
  exact ⟨noU, dependent_step (first_jump_needs common gap) noU⟩

/-! ## Two variations on what counts as a warrant -/

/-- A post-fixed set of claims can support itself. There need be no
well-founded order on the supporting arguments. -/
def Defended (s : Scheme W) (e p : Claim W) : Prop :=
  ∃ pool : Claim W → Prop, pool p ∧
    ∀ q, pool q → ∃ a : Raw s e q, ∀ r ∈ a.uses, pool (s.license r)

theorem Ground.defended (g : Ground s e p) : Defended s e p := by
  refine ⟨Ground s e, g, ?_⟩
  intro q h
  cases h with
  | certify a sub => exact ⟨a, sub⟩

/-- A different question. Would the rules be licensed at this world?
This criterion need not require the agent to possess a proof of the license. -/
def LicensedAt (s : Scheme W) (e : Claim W) (w : W) (p : Claim W) : Prop :=
  e w ∧ ∃ a : Raw s e p, ∀ r ∈ a.uses, s.license r w

def ReliableAt (s : Scheme W) (w : W) : Prop :=
  ∀ r : s.Rule, s.input r w → s.license r w → s.output r w

theorem Raw.local_sound (a : Raw s e p) {w : W} (he : e w) (hr : ReliableAt s w)
    (ok : ∀ r ∈ a.uses, s.license r w) : p w := by
  induction a with
  | given => exact he
  | deduce _ f ih => exact f w (ih ok)
  | both _ _ ia ib =>
    exact ⟨ia fun r h => ok r (List.mem_append.mpr (Or.inl h)),
           ib fun r h => ok r (List.mem_append.mpr (Or.inr h))⟩
  | project r _ ih =>
    exact hr r (ih fun t h => ok t (List.mem_cons_of_mem _ h)) (ok r List.mem_cons_self)

theorem Ground.local_sound (g : Ground s e p) {w : W} (he : e w)
    (hr : ReliableAt s w) : p w := by
  induction g with
  | certify a _ ih => exact a.local_sound he hr ih

theorem LicensedAt.true_of_reliable {w : W} (l : LicensedAt s e w p)
    (hr : ReliableAt s w) : p w := by
  obtain ⟨he, a, h⟩ := l
  exact a.local_sound he hr h

/-! ## A second semantics for finite model checks

Start with the worlds satisfying the evidence. Apply a rule only when the
input and license both hold throughout the remaining set. Retain those
worlds in which the output holds. A terminal run gives an exact decision
procedure on finite tables, including tables with cyclic dependencies.
-/

namespace Saturation

def Closed (s : Scheme W) (t : Claim W) : Prop :=
  ∀ r : s.Rule, Entails t (s.input r) → Entails t (s.license r) →
    Entails t (s.output r)

theorem raw_sound {t : Claim W} (a : Raw s e p) (start : Entails t e)
    (stable : Closed s t) (ok : ∀ r ∈ a.uses, Entails t (s.license r)) :
    Entails t p := by
  induction a with
  | given => exact start
  | deduce _ f ih => exact fun w h => f w (ih ok w h)
  | both _ _ ia ib =>
    exact fun w h =>
      ⟨ia (fun r hr => ok r (List.mem_append.mpr (Or.inl hr))) w h,
       ib (fun r hr => ok r (List.mem_append.mpr (Or.inr hr))) w h⟩
  | project r _ ih =>
    exact stable r (ih fun i hi => ok i (List.mem_cons_of_mem _ hi)) (ok r List.mem_cons_self)

/-- One rule application per step. A terminal set is meaningful even
when empty, in which case the accepted claims are inconsistent. -/
inductive Reach (s : Scheme W) (e : Claim W) : Claim W → Nat → Prop where
  | start : Reach s e e 0
  | applyRule {t : Claim W} {d : Nat} (prev : Reach s e t d) (r : s.Rule)
      (ready : Entails t (s.input r)) (permit : Entails t (s.license r)) :
      Reach s e (With t (s.output r)) (d + 1)

theorem Reach.valid {t : Claim W} {d : Nat} (run : Reach s e t d) :
    Ground s e t ∧ Entails t e := by
  induction run with
  | start => exact ⟨.of_entails (fun _ h => h), fun _ h => h⟩
  | applyRule _ r hi hl ih =>
    have input : Ground s e (s.input r) := ih.1.map fun w h => hi w h.2
    have permit : Ground s e (s.license r) := ih.1.map fun w h => hl w h.2
    exact ⟨ih.1.pair (.project r input permit), fun w h => ih.2 w h.1⟩

/-- Each reached fixed point agrees with the proof system on every query,
regardless of rule order. This implication does not require finiteness. -/
theorem exact_at_terminal {t : Claim W} {d : Nat} (run : Reach s e t d)
    (stable : Closed s t) (p : Claim W) : Ground s e p ↔ Entails t p := by
  constructor
  · intro g
    induction g with
    | certify a _ ih => exact raw_sound a run.valid.2 stable ih
  · intro h
    exact run.valid.1.map fun w hw => h w hw.2

open scoped Classical in
noncomputable def survivors (t : Claim W) : List W → Nat
  | [] => 0
  | x :: xs => if t x then survivors t xs + 1 else survivors t xs

theorem nonincrease (t q : Claim W) (xs : List W) :
    survivors (With t q) xs ≤ survivors t xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [survivors, With]
    by_cases h : t x
    · by_cases k : q x <;> simp [h, k] <;> omega
    · simp [h]
      exact ih

theorem decrease {t q : Claim W} {w : W} {xs : List W}
    (covered : w ∈ xs) (hw : t w) (bad : ¬ q w) :
    survivors (With t q) xs < survivors t xs := by
  induction xs with
  | nil => simp at covered
  | cons x xs ih =>
    rcases List.mem_cons.mp covered with eq | later
    · subst x
      have weak := nonincrease t q xs
      simp only [survivors, With]
      simp [hw, bad]
      omega
    · have smaller := ih later
      simp only [survivors, With]
      by_cases h : t x
      · by_cases k : q x <;> simp [h, k] <;> omega
      · simp [h]
        exact smaller

theorem step_exists {t : Claim W} (unstable : ¬ Closed s t) :
    ∃ r : s.Rule, Entails t (s.input r) ∧ Entails t (s.license r) ∧
        ∃ w, t w ∧ ¬ s.output r w := by
  apply Classical.byContradiction
  intro none
  apply unstable
  intro r i l w h
  apply Classical.byContradiction
  intro hn
  exact none ⟨r, i, l, w, h, hn⟩

/-- A list covering every world suffices. No bound on the number of rules
is needed for existence, though executable enumeration needs such a list. -/
theorem finite_characterization (s : Scheme W) (e : Claim W) (xs : List W)
    (covers : ∀ w, w ∈ xs) :
    ∃ t d, Reach s e t d ∧ d ≤ survivors e xs ∧ Closed s t ∧
      ∀ p, Ground s e p ↔ Entails t p := by
  have finish : ∀ budget (t : Claim W) d, Reach s e t d → survivors t xs < budget →
      ∃ u k, Reach s e u k ∧ k ≤ d + survivors t xs ∧ Closed s u := by
    intro budget
    induction budget with
    | zero =>
      intro t d run lt
      omega
    | succ budget ih =>
      intro t d run lt
      by_cases fixed : Closed s t
      · exact ⟨t, d, run, by omega, fixed⟩
      obtain ⟨r, hi, hl, w, hw, ho⟩ := step_exists fixed
      have dec := decrease (covers w) hw ho
      obtain ⟨u, k, path, limit, stop⟩ :=
        ih _ _ (.applyRule run r hi hl) (by omega)
      exact ⟨u, k, path, by omega, stop⟩
  obtain ⟨t, d, run, bound, fixed⟩ :=
    finish (survivors e xs + 1) e 0 .start (by omega)
  exact ⟨t, d, run, by omega, fixed, exact_at_terminal run fixed⟩

end Saturation

/-! ## One class of like-looking bread, arbitrarily many observations -/

namespace Bread

abbrev World := Nat → Bool

/-- Position zero is the first trial. A true result means nourishment. -/
def Past (k : Nat) : Claim World := fun w => ∀ i, i < k → w i = true

def Next (k : Nat) : Claim World := fun w => w k = true

def Success (k : Nat) : Claim World := fun w => Past k w → Next k w

/-- A principle about this reference class. At every positive stage,
if all earlier cases nourished, the projection is successful. -/
def UP : Claim World := fun w => ∀ k, 0 < k → Success k w

/-- At least two observations give at least one past trial of the rule. -/
def E (n : Nat) := Past (n + 2)
def Forecast (n : Nat) := Next (n + 2)

def Record (n : Nat) : Claim World :=
  fun w => ∀ k, 0 < k → k < n + 2 → Success k w

def steady : World := fun _ => true
def changeAt (n : Nat) : World := fun i => decide (i < n + 2)

theorem regular (n : Nat) : E n steady ∧ UP steady ∧ Forecast n steady :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩

theorem checked_record (n : Nat) : Entails (E n) (Record n) :=
  fun _ he k _ hk _ => he k hk

theorem change (n : Nat) :
    E n (changeAt n) ∧ Record n (changeAt n) ∧
    ¬ Forecast n (changeAt n) ∧ ¬ UP (changeAt n) := by
  have he : E n (changeAt n) := fun i hi => by simp [changeAt, hi]
  have hn : ¬ Forecast n (changeAt n) := by simp [Forecast, Next, changeAt]
  exact ⟨he, checked_record n _ he, hn, fun u => hn (u _ (by omega) he)⟩

/-- UP is stronger than a one-step forecast. With positive data it amounts
to the continuation of the regularity through every unobserved position. -/
theorem up_iff_continuation (n : Nat) (w : World) (he : E n w) :
    UP w ↔ ∀ k, n + 2 ≤ k → w k = true := by
  constructor
  · intro hu k _
    suffices h : ∀ j, Past (j + 1) w from h k k (by omega)
    intro j
    induction j with
    | zero =>
      intro i hi
      exact he i (by omega)
    | succ k ih =>
      intro i hi
      by_cases past : i < k + 1
      · exact ih i past
      · have eq : i = k + 1 := by omega
        rw [eq]
        exact hu _ (by omega) ih
  · intro h k _ _
    by_cases past : k < n + 2
    · exact he k past
    · exact h k (by omega)

theorem forecast_weaker (n : Nat) :
    ∃ w, E n w ∧ Forecast n w ∧ ¬ UP w := by
  obtain ⟨he, _, _, hu⟩ := change (n + 1)
  exact ⟨changeAt (n + 1), fun i hi => he i (by omega), he _ (by omega), hu⟩

/-- Two applications of a common practice, one to the next case and one
to the past record of that practice itself. -/
inductive Use where
  | object
  | track

def scheme (n : Nat) : Scheme World where
  Rule := Use
  input
    | .object => E n
    | .track => Record n
  output
    | .object => Forecast n
    | .track => UP
  license := fun _ => UP

def projectNext (n : Nat) : Raw (scheme n) (E n) (Forecast n) :=
  Raw.project (s := scheme n) (e := E n) Use.object .given

def projectRecord (n : Nat) : Raw (scheme n) (E n) UP :=
  Raw.project (s := scheme n) (e := E n) Use.track (.deduce .given (checked_record n))

theorem shared (n : Nat) : CommonLicense (scheme n) (E n) UP :=
  fun _ _ _ _ h => h.2

theorem bread_dilemma (n : Nat) :
    ¬ Ground (scheme n) (E n) UP ∧ ¬ Ground (scheme n) (E n) (Forecast n) := by
  obtain ⟨he, _, hn, hu⟩ := change n
  exact hume (shared n) ⟨changeAt n, he, hu⟩ (fun h => hn (h _ he))

/-- A substantive data premise is available, the attempted argument exists
and its visible premise fails to entail its conclusion. Nevertheless the
rule needs the principle under examination, even if the argument is padded
with arbitrary deductions, other projections or conjunctions. -/
theorem track_record (n : Nat) :
    Nonempty (Raw (scheme n) (E n) UP) ∧
    Entails (E n) (Record n) ∧ ¬ Entails (Record n) UP ∧
    Presupposes (scheme n) (E n) UP UP := by
  obtain ⟨he, hr, _, hu⟩ := change n
  exact ⟨⟨projectRecord n⟩, checked_record n, fun h => hu (h _ hr),
    first_jump_needs (shared n) (fun h => hu (h _ he))⟩

theorem circular_defense (n : Nat) :
    Defended (scheme n) (E n) UP ∧ Defended (scheme n) (E n) (Forecast n) ∧
    ¬ Ground (scheme n) (E n) UP ∧ ¬ Ground (scheme n) (E n) (Forecast n) := by
  let pool : Claim World → Prop := fun p => p = UP ∨ p = Forecast n
  have supp : ∀ q, pool q → ∃ a : Raw (scheme n) (E n) q,
      ∀ r ∈ a.uses, pool ((scheme n).license r) := by
    intro q h
    rcases h with rfl | rfl
    · exact ⟨projectRecord n, fun _ _ => Or.inl rfl⟩
    · exact ⟨projectNext n, fun _ _ => Or.inl rfl⟩
  exact ⟨⟨pool, Or.inl rfl, supp⟩, ⟨pool, Or.inr rfl, supp⟩, bread_dilemma n⟩

theorem licensed_is_factive (n : Nat) (w : World) : ReliableAt (scheme n) w := by
  intro r hi hu
  cases r with
  | object => exact hu (n + 2) (by omega) hi
  | track => exact hu

/-- Same evidence, different world-relative authority. -/
theorem external_alternative (n : Nat) :
    E n steady ∧ E n (changeAt n) ∧
    LicensedAt (scheme n) (E n) steady (Forecast n) ∧
    ¬ LicensedAt (scheme n) (E n) (changeAt n) (Forecast n) ∧
    ¬ Ground (scheme n) (E n) (Forecast n) := by
  obtain ⟨hs, hU, _⟩ := regular n
  obtain ⟨he, _, hn, _⟩ := change n
  exact ⟨hs, he, ⟨hs, projectNext n, fun _ _ => hU⟩,
    fun h => hn (h.true_of_reliable (licensed_is_factive n _)), (bread_dilemma n).2⟩

/-! ### Change one assumption while keeping both rule conclusions fixed -/

/-- Grant an independent premise for continued uniformity. The same
consequence relation now suffices even without any projections. -/
theorem stronger_premises (n : Nat) :
    Demonstrated (scheme n) (With (E n) UP) (Forecast n) := by
  exact demonstration_iff.mpr fun _ h => h.2 _ (by omega) h.1

def policy (n : Nat) (objectLicense trackLicense : Claim World) : Scheme World :=
  { scheme n with
    license := fun r => match r with
      | Use.object => objectLicense
      | Use.track => trackLicense }

/-- Keep the object projection dependent on UP. Allow any replacement
license for the appeal to past success. The evidence entails that license
exactly when the track-record argument can gain a foothold. -/
theorem track_gate (n : Nat) (ticket : Claim World) :
    (Ground (policy n UP ticket) (E n) UP ↔ Entails (E n) ticket) ∧
    (Ground (policy n UP ticket) (E n) (Forecast n) ↔ Entails (E n) ticket) := by
  obtain ⟨e, _, nf, nu⟩ := change n
  by_cases ent : Entails (E n) ticket
  · have gu : Ground (policy n UP ticket) (E n) UP :=
      Ground.project (s := policy n UP ticket) (e := E n) Use.track
        (.of_entails (checked_record n)) (.of_entails ent)
    have gf : Ground (policy n UP ticket) (E n) (Forecast n) :=
      Ground.project (s := policy n UP ticket) (e := E n) Use.object
        (.of_entails (fun _ h => h)) gu
    exact ⟨⟨fun _ => ent, fun _ => gu⟩, ⟨fun _ => ent, fun _ => gf⟩⟩
  · have fixed : ∀ p, Ground (policy n UP ticket) (E n) p ↔ Entails (E n) p := by
      apply no_amplification_iff.mpr
      intro r _ hl
      cases r with
      | object => exact False.elim (nu (hl _ e))
      | track => exact False.elim (ent hl)
    exact ⟨⟨fun g => False.elim (nu ((fixed _).mp g _ e)), fun h => False.elim (ent h)⟩,
      ⟨fun g => False.elim (nf ((fixed _).mp g _ e)), fun h => False.elim (ent h)⟩⟩

/-- If the record is accepted as its own sufficient warrant for the
projection to future reliability, both claims become grounded. The risk
of the forecast has not changed. -/
theorem permissive_track (n : Nat) :
    Ground (policy n UP (Record n)) (E n) UP ∧
    Ground (policy n UP (Record n)) (E n) (Forecast n) ∧
    ¬ Entails (E n) (Forecast n) := by
  have gate := track_gate n (Record n)
  exact ⟨gate.1.mpr (checked_record n), gate.2.mpr (checked_record n),
    fun h => (change n).2.2.1 (h _ (change n).1)⟩

/-- Change only the object-level license instead. A forecast can now be
grounded while the general principle still lacks a certificate. -/
theorem permissive_object (n : Nat) :
    Ground (policy n (Record n) UP) (E n) (Forecast n) ∧
    ¬ Ground (policy n (Record n) UP) (E n) UP := by
  refine ⟨Ground.project (s := policy n (Record n) UP) (e := E n) Use.object
    (.of_entails (fun _ h => h)) (.of_entails (checked_record n)), ?_⟩
  obtain ⟨w, he, hf, hu⟩ := forecast_weaker n
  intro g
  apply hu
  refine g.local_sound he ?_
  intro r _ hl
  cases r with
  | object => exact hf
  | track => exact hl

end Bread

/-! ## The hidden-power reply in Treatise 1.3.6.8–10

Grant a perfect connection between effect and power at each occasion.
All occasions are of the same observable kind. The link is contemporaneous,
so the disputed transition to a fresh occasion can still be missing.
-/

namespace Powers

structure World where
  effect : Nat → Bool
  power : Nat → Bool
  linked : ∀ i, effect i = power i

def Seen (n : Nat) : Claim World := fun w => Bread.E n w.effect
def EarlierPower (n : Nat) : Claim World := fun w => Bread.E n w.power
def SamePower (n : Nat) : Claim World := fun w => w.power (n+2) = w.power 0
def Predicted (n : Nat) : Claim World := fun w => Bread.Forecast n w.effect

theorem past_power (n : Nat) : Entails (Seen n) (EarlierPower n) := by
  intro w h i hi
  rw [← w.linked]
  exact h i hi

/-- Given the observations, persistence of power at the new occasion and
success of the forecast are interchangeable targets for further evidence. -/
theorem shifted_burden (n : Nat) (extra : Claim World) :
    Entails (With (Seen n) extra) (SamePower n) ↔
    Entails (With (Seen n) extra) (Predicted n) := by
  constructor
  · intro h w hw
    change w.effect (n + 2) = true
    rw [w.linked]
    exact (h w hw).trans (past_power n w hw.1 0 (by omega))
  · intro h w hw
    unfold SamePower
    rw [past_power n w hw.1 0 (by omega), ← w.linked]
    exact h w hw

theorem hidden_change (n : Nat) :
    ∃ w, Seen n w ∧ EarlierPower n w ∧ ¬ SamePower n w ∧ ¬ Predicted n w := by
  let w : World := ⟨Bread.changeAt n, Bread.changeAt n, fun _ => rfl⟩
  have h : Seen n w := (Bread.change n).1
  have fail : ¬ Predicted n w := (Bread.change n).2.2.1
  refine ⟨w, h, past_power n w h, ?_, fail⟩
  intro same
  apply fail
  change w.effect (n+2) = true
  rw [w.linked]
  exact same.trans (past_power n w h 0 (by omega))

end Powers

/-! ## A regress with no repeated license

A new method can be used to vouch for each preceding method. Merely
replacing the shared presupposition by distinct ones need not suffice.
-/

namespace Regress

abbrev World := Bool × (Nat → Bool)
def Record : Claim World := fun w => w.1 = true
def Trust (k : Nat) : Claim World := fun w => w.2 k = true

def scheme : Scheme World where
  Rule := Nat
  input := fun _ => Record
  output := Trust
  license := fun k => Trust (k + 1)

theorem distinct_license (k : Nat) :
    ∃ w, Record w ∧ Trust (k + 1) w ∧ ¬ Trust k w := by
  exact ⟨(true, fun i => decide (i = k + 1)), rfl, by simp [Trust], by simp [Trust]⟩

theorem regress (k : Nat) :
    Defended scheme Record (Trust k) ∧ ¬ Ground scheme Record (Trust k) ∧
    ¬ CommonLicense scheme Record (Trust k) := by
  have closure : ∀ p, Ground scheme Record p ↔ Entails Record p := by
    apply no_amplification_iff.mpr
    intro r _ h
    exact False.elim (Bool.noConfusion (h (true, fun _ => false) rfl))
  obtain ⟨w, hr, hn, fail⟩ := distinct_license k
  have gap : ¬ Entails Record (Trust k) := fun h => fail (h _ hr)
  refine ⟨⟨fun p => ∃ j, p = Trust j, ⟨k, rfl⟩, ?_⟩,
    fun h => gap ((closure _).mp h), ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨Raw.project (s := scheme) (e := Record) j .given,
      fun r _ => ⟨Nat.succ r, rfl⟩⟩
  · exact fun common => fail (common k (fun _ h => h) gap w ⟨hr, hn⟩)

/-- Supply one independent warrant at any finite distance. -/
theorem anchored (k depth : Nat) :
    Ground scheme (With Record (Trust (k + depth))) (Trust k) := by
  induction depth generalizing k with
  | zero => exact .of_entails fun _ h => h.2
  | succ d ih =>
    have next := ih (k + 1)
    rw [show k + 1 + d = k + (d + 1) by omega] at next
    exact Ground.project (s := scheme) (e := With Record (Trust (k + (d + 1)))) k
      (.of_entails (fun _ h => h.1)) next

end Regress

/-! ## Material warrants, after Norton

The element / wax comparison distinguishes evidential support for a local
license from the universal reliability of projection. A report that known
elements have agreed in controlled trials is finite supporting background.
The new projection remains fallible even with this background.
-/

namespace Material

inductive Kind where
  | bismuth
  | wax

structure Lab where
  elemental : Kind → Bool
  agrees : Kind → Nat → Bool
  controls : Nat → Bool

def Sample (k : Kind) : Claim Lab := fun w => w.agrees k 0 = true

def Stable (k : Kind) : Claim Lab := fun w => ∀ i, w.agrees k i = true

def AllStable : Claim Lab := fun w => ∀ k, Stable k w

def Element (k : Kind) : Claim Lab := fun w => w.elemental k = true

def Tested (n : Nat) : Claim Lab := fun w => ∀ i, i < n + 1 → w.controls i = true

def Assays : Claim Lab := fun w =>
  (∀ k, Sample k w) ∧ Element .bismuth w ∧ ¬ Element .wax w

def E (n : Nat) := With Assays (Tested n)

def scheme (n : Nat) : Scheme Lab where
  Rule := Kind
  input := Sample
  output := Stable
  license := fun k => With (Element k) (Tested n)

def run (controls metal wax : Bool) : Lab where
  elemental
    | .bismuth => true
    | .wax => false
  agrees
    | _, 0 => true
    | .bismuth, _ + 1 => metal
    | .wax, _ + 1 => wax
  controls := fun _ => controls

theorem assays (c m x : Bool) : Assays (run c m x) := by
  refine ⟨?_, rfl, ?_⟩
  · intro k
    cases k <;> rfl
  · exact fun h => Bool.noConfusion h

theorem run_ok (n : Nat) (m x : Bool) : E n (run true m x) :=
  ⟨assays _ _ _, fun _ _ => rfl⟩

theorem metal_supported (n : Nat) :
    Ground (scheme n) (E n) (Stable .bismuth) := by
  apply Ground.project (s := scheme n) (e := E n) Kind.bismuth
  · exact .of_entails fun _ h => h.1.1 .bismuth
  · exact .of_entails fun _ h => ⟨h.1.2.1, h.2⟩

/-- An exact characterization of all grounded claims in this model.
It also checks that allowing deductive closure has not given the theory
an inconsistent collection of claims. -/
theorem local_closure (n : Nat) (p : Claim Lab) :
    Ground (scheme n) (E n) p ↔ Entails (With (E n) (Stable .bismuth)) p := by
  constructor
  · intro gp w h
    refine gp.local_sound h.1 ?_
    intro k _ hk
    cases k with
    | bismuth => exact h.2
    | wax => exact False.elim (h.1.1.2.2 hk.1)
  · exact fun f => (metal_supported n).map f

theorem selective (n : Nat) :
    Ground (scheme n) (E n) (Stable .bismuth) ∧
    ¬ Entails (E n) (Stable .bismuth) ∧
    ¬ Ground (scheme n) (E n) (Stable .wax) ∧
    ¬ Ground (scheme n) (E n) AllStable ∧
    ¬ CommonLicense (scheme n) (E n) AllStable := by
  have risk : ¬ Entails (E n) (Stable .bismuth) := by
    intro h
    exact Bool.noConfusion (h _ (run_ok n false false) 1)
  have model : With (E n) (Stable .bismuth) (run true true false) := by
    refine ⟨run_ok n true false, ?_⟩
    intro i
    cases i <;> rfl
  have waxFails : ¬ Stable .wax (run true true false) := fun h => Bool.noConfusion (h 1)
  have noGlobal : ¬ AllStable (run true true false) := fun h => waxFails (h .wax)
  refine ⟨metal_supported n, risk, ?_, ?_, ?_⟩
  · exact fun g => waxFails ((local_closure n _).mp g _ model)
  · exact fun g => noGlobal ((local_closure n _).mp g _ model)
  · intro common
    have blocked := hume common ⟨_, model.1, noGlobal⟩ risk
    exact blocked.2 (metal_supported n)

/-- Remove only the favorable record of controls, keeping the classifications
and the same initial observations. No new claim is now grounded. -/
theorem without_record (n : Nat) (p : Claim Lab) :
    Ground (scheme n) Assays p ↔ Entails Assays p := by
  apply (no_amplification_iff (s := scheme n) (e := Assays)).mpr _ p
  intro r _ hlic
  have bad : Tested n (run false true true) := (hlic _ (assays _ _ _)).2
  exact False.elim (Bool.noConfusion (bad 0 (by omega)))

/-! ### A defeater, suggested by Norton's sulfur example (p. 651 n. 1)

The two form labels and two readings are qualitative. The extra background
fact links differing forms at the first two trials to differing readings.
A policy that grants categorical acceptance indefinitely produces a
contradiction. A revised policy checks whether a defeater has been established
from the current evidence. This is an explicit change to the rule policy.
-/

namespace Allotropy

structure Trial where
  elemental : Bool
  controls : Nat → Bool
  form : Nat → Bool
  reading : Nat → Bool
  separates : form 0 ≠ form 1 → reading 0 ≠ reading 1

def Test (n : Nat) : Claim Trial :=
  fun w => w.elemental = true ∧ ∀ i, i < n + 1 → w.controls i = true

def First : Claim Trial := fun w => w.reading 0 = false
def Generalization : Claim Trial := fun w => ∀ i, w.reading i = w.reading 0
def TwoForms : Claim Trial := fun w => w.form 0 ≠ w.form 1
def Initial (n : Nat) := With First (Test n)
def Revealed (n : Nat) := With (Initial n) TwoForms

def unguarded (n : Nat) : Scheme Trial where
  Rule := Unit
  input := fun _ => First
  output := fun _ => Generalization
  license := fun _ => Test n

def guarded (n : Nat) (evidence : Claim Trial) : Scheme Trial :=
  { unguarded n with
    license := fun _ w => Test n w ∧ ¬ Entails evidence TwoForms }

def sample (different : Bool) : Trial where
  elemental := true
  controls := fun _ => true
  form := fun i => if i = 0 then false else different
  reading := fun i => if i = 0 then false else different
  separates := fun h => h

theorem initial_ok (n : Nat) (b : Bool) : Initial n (sample b) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem defeated (n : Nat) :
    (∃ w, Revealed n w) ∧
    Ground (guarded n (Initial n)) (Initial n) Generalization ∧
    Ground (unguarded n) (Revealed n) (fun _ => False) ∧
    ¬ Ground (guarded n (Revealed n)) (Revealed n) Generalization ∧
    Ground (guarded n (Revealed n)) (Revealed n) (fun w => ¬ Generalization w) := by
  have live : Revealed n (sample true) :=
    ⟨initial_ok _ _, fun h => Bool.noConfusion h⟩
  have absent : ¬ Entails (Initial n) TwoForms :=
    fun h => h _ (initial_ok n false) rfl
  have counter : Entails (Revealed n) (fun w => ¬ Generalization w) :=
    fun w hw g => w.separates hw.2 (g 1).symm
  have naive : Ground (unguarded n) (Revealed n) Generalization :=
    Ground.project (s := unguarded n) (e := Revealed n) ()
      (.of_entails (fun _ h => h.1.1)) (.of_entails (fun _ h => h.1.2))
  refine ⟨⟨_, live⟩, ?_, naive.map (fun w h => counter w h.1 h.2), ?_,
    Ground.of_entails counter⟩
  · exact Ground.project (s := guarded n (Initial n)) (e := Initial n) ()
      (.of_entails (fun _ h => h.1)) (.of_entails (fun _ h => ⟨h.2, absent⟩))
  · intro accepted
    apply counter _ live
    refine accepted.local_sound live ?_
    intro _ _ h
    exact False.elim (h.2 fun _ he => he.2)

end Allotropy

end Material

/-! ## A distinct response involving probabilities

This model does not identify Humean "probable" reasoning with a numerical
degree of belief. It asks whether making the target comparative probability
instead of certainty removes all dependence on extra assumptions.
-/

namespace Urn

/-- Two possible urns. The high urn favors true by two balls to one.
The low urn reverses those counts. Draws are with replacement. -/
structure Prior where
  high : Nat
  low : Nat
  highPos : 0 < high
  lowPos : 0 < low

def ways (favored : Bool) : List Bool → Nat
  | [] => 1
  | x :: xs => (if x = favored then 2 else 1) * ways favored xs

theorem ways_pos (b : Bool) (xs : List Bool) : 0 < ways b xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    unfold ways
    split <;> omega

theorem ways_perm (b : Bool) {xs ys : List Bool} (perm : xs.Perm ys) :
    ways b xs = ways b ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [ways, ih]
  | swap x y xs => simp only [ways, Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Probability numerator for a finite ordered history. At depth k the
common denominator is (high + low) * 3^k. The newest draw comes first. -/
def mass (p : Prior) (xs : List Bool) : Nat :=
  p.high * ways true xs + p.low * ways false xs

theorem full_support (p : Prior) (xs : List Bool) : 0 < mass p xs :=
  Nat.add_pos_left (Nat.mul_pos p.highPos (ways_pos true xs)) _

theorem exchangeable (p : Prior) {xs ys : List Bool} (perm : xs.Perm ys) :
    mass p xs = mass p ys := by
  simp only [mass, ways_perm true perm, ways_perm false perm]

theorem branches (p : Prior) (xs : List Bool) :
    mass p (true :: xs) = 2 * (p.high * ways true xs) + p.low * ways false xs ∧
    mass p (false :: xs) = p.high * ways true xs + 2 * (p.low * ways false xs) := by
  simp [mass, ways, Nat.mul_left_comm]

/-- Finite marginal consistency after accounting for the changing denominator. -/
theorem marginal (p : Prior) (xs : List Bool) :
    mass p (true :: xs) + mass p (false :: xs) = 3 * mass p xs := by
  rw [(branches p xs).1, (branches p xs).2, mass]
  omega

/-- Sum over all k-step extensions without importing a measure library. -/
def treeSum (p : Prior) (xs : List Bool) : Nat → Nat
  | 0 => mass p xs
  | k + 1 => treeSum p (true :: xs) k + treeSum p (false :: xs) k

theorem tree_total (p : Prior) (k : Nat) (xs : List Bool) :
    treeSum p xs k = mass p xs * 3 ^ k := by
  induction k generalizing xs with
  | zero => simp [treeSum]
  | succ k ih =>
    rw [treeSum, ih, ih, ← Nat.add_mul, marginal, Nat.pow_succ]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem normalized (p : Prior) (k : Nat) :
    treeSum p [] k = (p.high + p.low) * 3 ^ k := by
  simp [tree_total, mass, ways]

/-- Compare the two possible next draws given the same history. Both
numerators have the same strictly positive denominator. -/
def Favors (p : Prior) (xs : List Bool) (b : Bool) : Prop :=
  mass p ((!b) :: xs) < mass p (b :: xs)

theorem prediction (p : Prior) (xs : List Bool) :
    (Favors p xs true ↔ p.low * ways false xs < p.high * ways true xs) ∧
    (Favors p xs false ↔ p.high * ways true xs < p.low * ways false xs) := by
  simp only [Favors, Bool.not_true, Bool.not_false, (branches p xs).1, (branches p xs).2]
  omega

/-- For *every* finite history two positive priors on these same urns
give opposite predictive rankings. The priors can depend on the history
when constructing the pair of countermodels. -/
theorem prior_sensitivity (xs : List Bool) :
    ∃ p q : Prior, Favors p xs true ∧ Favors q xs false := by
  let h := ways true xs
  let l := ways false xs
  have hp : 0 < h := ways_pos _ _
  have lp : 0 < l := ways_pos _ _
  refine ⟨⟨l + 1, h, by omega, hp⟩, ⟨l, h + 1, lp, by omega⟩,
    (prediction _ xs).1.mpr ?_, (prediction _ xs).2.mpr ?_⟩
  · change h * l < (l + 1) * h
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm l h]
    omega
  · change l * h < (h + 1) * l
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm l h]
    omega

theorem unanimous (p : Prior) (n : Nat) :
    Favors p (List.replicate n true) true ↔ p.low < p.high * 2 ^ n := by
  have counts : ways true (List.replicate n true) = 2 ^ n ∧
      ways false (List.replicate n true) = 1 := by
    induction n with
    | zero => simp [ways]
    | succ n ih => simp [List.replicate_succ, ways, ih.1, ih.2, Nat.pow_succ, Nat.mul_comm]
  rw [(prediction _ _).1, counts.1, counts.2, Nat.mul_one]

/-- The opposite quantifier order. Each fixed positive prior eventually
favors another success on an all-success history. -/
theorem fixed_prior (p : Prior) :
    ∃ cutoff, ∀ n, cutoff ≤ n → Favors p (List.replicate n true) true := by
  refine ⟨p.low, ?_⟩
  intro n h
  apply (unanimous p n).mpr
  have grows : n + 1 ≤ 2 ^ n := by
    clear h
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  have more := Nat.le_mul_of_pos_left (2 ^ n) p.highPos
  omega

theorem no_uniform_cutoff :
    ¬ ∃ cutoff, ∀ p : Prior, ∀ n, cutoff ≤ n → Favors p (List.replicate n true) true := by
  rintro ⟨n, h⟩
  obtain ⟨_, q, _, hq⟩ := prior_sensitivity (List.replicate n true)
  exact Nat.lt_asymm (h q n (Nat.le_refl _)) hq

end Urn

/-! ## Joint dependence

No individual rule need presuppose the whole disputed principle. The
collective licenses used in one argument might jointly entail it. A finite
height bound lets us descend through a conjunction of different licenses.
-/

namespace Joint

/-- The height counts layers of certificates for licenses, irrespective of
the number of steps inside a raw argument. -/
def Stage (s : Scheme W) (e : Claim W) : Nat → Claim W → Prop
  | 0, p => Entails e p
  | n + 1, p => ∃ a : Raw s e p, ∀ r ∈ a.uses, Stage s e n (s.license r)

variable {n : Nat}

theorem incr (h : Stage s e n p) : Stage s e (n+1) p := by
  induction n generalizing p with
  | zero => exact ⟨.deduce .given h, by simp [Raw.uses]⟩
  | succ n ih =>
    obtain ⟨a, sub⟩ := h
    exact ⟨a, fun r hr => ih (sub r hr)⟩

theorem enlarge {m : Nat} (h : Stage s e n p) (le : n ≤ m) : Stage s e m p := by
  induction le with
  | refl => exact h
  | step _ ih => exact incr ih

theorem bound (xs : List s.Rule)
    (h : ∀ r ∈ xs, ∃ n, Stage s e n (s.license r)) :
    ∃ n, ∀ r ∈ xs, Stage s e n (s.license r) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons r rs ih =>
    obtain ⟨n, head⟩ := h r List.mem_cons_self
    obtain ⟨m, tail⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨max n m, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hr
    · exact enlarge head (Nat.le_max_left _ _)
    · exact enlarge (tail t hr) (Nat.le_max_right _ _)

theorem finite_height : Ground s e p ↔ ∃ n, Stage s e n p := by
  constructor
  · intro g
    induction g with
    | certify a _ ih =>
      obtain ⟨n, h⟩ := bound a.uses ih
      exact ⟨n+1, a, h⟩
  · rintro ⟨n, h⟩
    induction n generalizing p with
    | zero => exact Ground.of_entails h
    | succ n ih =>
      obtain ⟨a, sub⟩ := h
      exact .certify a fun r hr => ih (sub r hr)

theorem consequence (h : Stage s e n p) (f : Entails (With e p) q) :
    Stage s e n q := by
  cases n with
  | zero => exact fun w he => f w ⟨he, h w he⟩
  | succ n =>
    obtain ⟨a, sub⟩ := h
    exact ⟨.deduce (.both .given a) f, sub⟩

theorem pair (hp : Stage s e n p) (hq : Stage s e n q) : Stage s e n (With p q) := by
  cases n with
  | zero => exact fun w h => ⟨hp w h, hq w h⟩
  | succ n =>
    obtain ⟨a, sa⟩ := hp
    obtain ⟨b, sb⟩ := hq
    exact ⟨.both a b, fun r hr => (List.mem_append.mp hr).elim (sa r) (sb r)⟩

def Bundle (s : Scheme W) (xs : List s.Rule) : Claim W :=
  fun w => ∀ r ∈ xs, s.license r w

theorem collect (xs : List s.Rule) (h : ∀ r ∈ xs, Stage s e n (s.license r)) :
    Stage s e n (Bundle s xs) := by
  induction xs with
  | nil =>
    have first : Stage s e 0 (Bundle s []) := fun _ _ _ h => False.elim (by simp at h)
    exact enlarge first (Nat.zero_le _)
  | cons r rs ih =>
    have both := pair (h r List.mem_cons_self)
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine consequence both ?_
    intro w hw t ht
    rcases List.mem_cons.mp ht with rfl | hr
    · exact hw.2.1
    · exact hw.2.2 t hr

def NeedsTogether (a : Raw s e p) (u : Claim W) : Prop :=
  Entails (With e (Bundle s a.uses)) u

theorem from_one (a : Raw s e p) (dep : Needs a u) : NeedsTogether a u := by
  obtain ⟨r, hr, h⟩ := dep
  exact fun w hw => h w ⟨hw.1, hw.2 r hr⟩

theorem joint_dilemma (change : ∃ w, e w ∧ ¬ u w)
    (probable : ∀ a : Raw s e u, a.uses ≠ [] → NeedsTogether a u) :
    ¬ Ground s e u := by
  intro g
  obtain ⟨w, he, hu⟩ := change
  obtain ⟨n, h⟩ := finite_height.mp g
  clear g
  induction n with
  | zero => exact hu (h w he)
  | succ n ih =>
    obtain ⟨a, sub⟩ := h
    by_cases empty : a.uses = []
    · exact hu (demonstration_iff.mp ⟨a, empty⟩ w he)
    · exact ih (consequence (collect a.uses sub) (probable a empty))

theorem joint_dependent (dep : ∀ a : Raw s e p, NeedsTogether a u)
    (blocked : ¬ Ground s e u) : ¬ Ground s e p := by
  intro g
  obtain ⟨n, h⟩ := finite_height.mp g
  obtain ⟨a, sub⟩ := incr h
  exact blocked (finite_height.mpr ⟨n, consequence (collect a.uses sub) (dep a)⟩)

/-! Two independently varying halves of a principle. Neither alone entails
the conjunction. All raw arguments for the conjunction need it collectively. -/
namespace Split

abbrev World := Bool × Bool
def Data : Claim World := fun _ => True
def piece (flag : Bool) : Claim World :=
  if flag then fun w => w.1 = true else fun w => w.2 = true
def target := With (piece true) (piece false)
def scheme : Scheme World where
  Rule := Bool
  input := fun _ => Data
  output := piece
  license := piece

theorem strict :
    Nonempty (Raw scheme Data target) ∧
    ¬ Presupposes scheme Data target target ∧
    (∀ a : Raw scheme Data target, NeedsTogether a target) ∧
    ¬ Ground scheme Data target := by
  have together : ∀ a : Raw scheme Data target, NeedsTogether a target := by
    intro a w h
    exact a.local_sound h.1 (fun _ _ x => x) h.2
  let arg : Raw scheme Data target :=
    .both (Raw.project (s := scheme) (e := Data) true .given)
          (Raw.project (s := scheme) (e := Data) false .given)
  have failure : ∃ w, Data w ∧ ¬ target w :=
    ⟨(true, false), True.intro, fun h => Bool.noConfusion h.2⟩
  refine ⟨⟨arg⟩, ?_, together, joint_dilemma failure (fun a _ => together a)⟩
  intro h
  obtain ⟨r, _, hr⟩ := h arg
  cases r with
  | false => exact Bool.noConfusion (hr (false, true) ⟨True.intro, rfl⟩).1
  | true => exact Bool.noConfusion (hr (true, false) ⟨True.intro, rfl⟩).2

end Split

end Joint

end Reconstruction

end Philosophy.Arguments.Induction
end
