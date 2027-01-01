module

public import Philosophy.Logic.Bilateral.Examples

/-!
# Three worked examples of first-degree entailment

The semantics comes from `Philosophy.Logic.Bilateral`. Following the four-valued
presentation in Yaroslav Shramko, *First-Degree Entailment and Binary Consequence
Systems* (2020), §1, Definitions 1–2, a claim can have positive support, negative
support, both, or neither. We ask what preserves positive support from jointly
designated premises. These are constructed examples.

* `Catalogue` adapts the standalone `Disagreement` example. Which fields need
  an answer for a comparison of conflicting records?
* `Dispatch` uses Belnap's two orders as presented by Melvin Fitting in
  [*Bilattices and the Semantics of Logic Programming*, §2, Fig. 1](https://melvinfitting.org/bookspapers/pdf/papers/BilSemLP.pdf#page=4).
  Does pooling reports agree with disjunction?
* `SeaBattle` asks how much can be inferred about an unsettled prediction from
  the status of a compound containing it. We assume a gap for the prediction
  in one scenario. This makes no general claim about future tense.
-/

@[expose] public section
namespace Philosophy.Examples.Information
open Philosophy.Logic.Bilateral

namespace Catalogue

/- Two extracts disagree on whether the catalogue lists a volume. The shelf
check is a separate matter. A third field concerns an unrelated acquisition.
We compare patterns of reported answers without deciding which is accurate. -/

inductive Field where
  | listed
  | onShelf
  | donated

abbrev listed : Formula Field := .atom .listed
abbrev onShelf : Formula Field := .atom .onShelf
abbrev donated : Formula Field := .atom .donated
def reports := pair listed listed.neg

/-- Agreement requires evidence for two yes answers or for two no answers. -/
def matchReport := (listed.conj onShelf).disj (listed.neg.conj onShelf.neg)

/-- A positive record of opposite answers uses the two cross-pairings. -/
def mismatch := (listed.conj onShelf.neg).disj (listed.neg.conj onShelf)

/-- The conflicting extracts supply both catalogue answers. With even one
shelf answer we can support both patterns, whichever answer it is. -/
theorem patterns {D : Evidence → Prop} {v : Field → Evidence} (m : Models D reports v) :
    (Holds v matchReport ↔ LP (v .onShelf)) ∧
    (Holds v mismatch ↔ LP (v .onShelf)) := by
  obtain ⟨_, yes, no⟩ := models_pair_iff.mp m
  unfold matchReport mismatch
  simp only [holds_disj, holds_conj, yes, no, true_and]
  exact ⟨Iff.rfl, or_comm⟩

/-- With no restriction on the shelf value, a gap remains possible.
The acquisition field is false-only in this witness to test explosion. -/
def archive (shelf : Evidence) : Field → Evidence
  | .listed => .glut
  | .onShelf => shelf
  | .donated => .falseOnly

theorem archive_models (shelf : Evidence) : Models FDE reports (archive shelf) :=
  models_pair_iff.mpr ⟨fun _ => trivial, rfl, rfl⟩

theorem lp_outcomes :
    Entails LP reports (matchReport.conj mismatch) ∧ ¬Entails LP reports donated := by
  have m : Models LP reports (archive .trueOnly) := by
    refine models_pair_iff.mpr ⟨?_, rfl, rfl⟩
    intro a
    cases a
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨?_, fun h => Bool.false_ne_true (h _ m)⟩
  intro v h
  exact (holds_conj ..).mpr ⟨(patterns h).1.mpr (h.admissible _),
    (patterns h).2.mpr (h.admissible _)⟩

theorem classical_outcomes :
    Entails Bivalent reports donated ∧ ¬Satisfiable Bivalent reports :=
  ⟨classical_explosion listed donated, classical_contradiction_unsatisfiable listed⟩

/-- In FDE the absence of a match and support for its negation can
coexist without any actual pairing of opposite answers. -/
theorem missing_check :
    Countermodel FDE reports matchReport (archive .gap) ∧
    Holds (archive .gap) matchReport.neg ∧ ¬Holds (archive .gap) mismatch :=
  ⟨⟨archive_models _, Bool.false_ne_true⟩, rfl, Bool.false_ne_true⟩

/-- Add excluded middle just for fields whose records must contain an answer. -/
def covered (fields : Field → Prop) : Premises Field :=
  fun p => reports p ∨ ∃ a, fields a ∧ p = .disj (.atom a) (.neg (.atom a))

/-- Requiring a shelf answer is necessary and sufficient among all these
repairs. Requiring answers only on other fields never suffices. -/
theorem repair_iff (fields : Field → Prop) :
    Entails FDE (covered fields) (matchReport.conj mismatch) ↔ fields .onShelf := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro absent
    apply missing_check.1.fails
    apply (entails_conj_iff.mp h).1
    refine ⟨fun _ => trivial, ?_⟩
    rintro p (t | ⟨a, f, rfl⟩)
    · exact (archive_models _).holds p t
    cases a
    · rfl
    · exact (absent f).elim
    · rfl
  intro f v m
  have r : Models FDE reports v :=
    ⟨m.admissible, fun p h => m.holds p (.inl h)⟩
  have t : LP (v .onShelf) := (holds_disj v onShelf onShelf.neg).mp
    (m.holds _ (.inr ⟨.onShelf, f, rfl⟩))
  exact (holds_conj ..).mpr ⟨(patterns r).1.mpr t, (patterns r).2.mpr t⟩

/-- Even the strongest repair of this kind cannot establish a donation. -/
theorem no_explosion (fields : Field → Prop) : ¬Entails FDE (covered fields) donated := by
  intro h
  apply lp_outcomes.2
  apply lp_iff_fde_with_excluded_middle.mpr
  apply h.weaken
  rintro p (t | ⟨a, _, rfl⟩)
  · exact .inl t
  exact .inr ⟨a, rfl⟩

end Catalogue

namespace Dispatch

/- The station receives two independently submitted records of the same
departure. Pool each field by retaining every positive and negative report.
This is the join in the information order on values. -/

def merge (e f : Evidence) : Evidence :=
  ⟨e.positive || f.positive, e.negative || f.negative⟩

theorem merge_below_iff (e f g : Evidence) :
    (merge e f).Below g ↔ e.Below g ∧ f.Below g := by
  simp only [Evidence.Below, merge, Bool.or_eq_true]
  constructor
  · rintro ⟨yes, no⟩
    exact ⟨⟨fun h => yes (.inl h), fun h => no (.inl h)⟩,
      ⟨fun h => yes (.inr h), fun h => no (.inr h)⟩⟩
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
  exact ⟨fun h => h.elim a c, fun h => h.elim b d⟩

/-- Negation preserves the information join. For ordinary disjunction it
exchanges the connective with conjunction, by De Morgan's law. -/
theorem negation (e f : Evidence) :
    (merge e f).neg = merge e.neg f.neg ∧ (e.disj f).neg = e.neg.conj f.neg :=
  ⟨rfl, Evidence.neg_disj e f⟩

/-- One source says the train left and the other denies it. A disjunction
of the two entries loses the negative report. -/
theorem conflict :
    merge .trueOnly .falseOnly = .glut ∧
    Evidence.trueOnly.disj .falseOnly = .trueOnly ∧
    ¬Evidence.falseOnly.Below (Evidence.trueOnly.disj .falseOnly) :=
  ⟨rfl, rfl, fun h => Bool.false_ne_true (h.2 rfl)⟩

/-- Give two atomic positions the reports as their respective values.
Object-language disjunction implements pooling on these two inputs exactly
when the sources agree on the negative component. -/
theorem merge_eq_disjunction_iff (v : Bool → Evidence) :
    merge (v false) (v true) = eval v (.disj (.atom false) (.atom true)) ↔
      (v false).negative = (v true).negative := by
  simp only [merge, eval, Evidence.disj, Evidence.mk.injEq, true_and]
  cases (v false).negative <;> cases (v true).negative <;> decide

variable {α : Type}

def pool (u v : α → Evidence) (a : α) := merge (u a) (v a)

/-- Pooling first retains all support that either source separately
gave the formula. This includes support for its negation. -/
theorem preservation (u v : α → Evidence) (p : Formula α) :
    (merge (eval u p) (eval v p)).Below (eval (pool u v) p) := by
  have both (a : α) : (u a).Below (pool u v a) ∧ (v a).Below (pool u v a) :=
    (merge_below_iff ..).mp ⟨id, id⟩
  exact (merge_below_iff ..).mpr
    ⟨eval_mono (fun a => (both a).1) p, eval_mono (fun a => (both a).2) p⟩

inductive Event where
  | departed
  | green

/-- The conductor reports departure and says nothing about the signal. -/
def conductor : Event → Evidence
  | .departed => .trueOnly
  | .green => .gap

/-- The platform observer denies departure and reports a green signal. -/
def platform : Event → Evidence
  | .departed => .falseOnly
  | .green => .trueOnly

def departureOnGreen : Formula Event := .conj (.atom .departed) (.atom .green)

/-- Pooling first also permits a new combination across sources. Neither
alone supports the conjunction, yet the pooled record supports both sides. -/
theorem combined :
    ¬Holds conductor departureOnGreen ∧ ¬Holds platform departureOnGreen ∧
    eval (pool conductor platform) departureOnGreen = .glut ∧
    merge (eval conductor departureOnGreen) (eval platform departureOnGreen) = .falseOnly :=
  ⟨Bool.false_ne_true, Bool.false_ne_true, rfl, rfl⟩

end Dispatch

namespace SeaBattle

/- Today's log says a lookout was posted. The question of a sea battle
tomorrow may be left open. The two claims are independent atoms. The gap
is a stipulated way to record an unsettled forecast in this example. -/

inductive Claim where
  | lookout
  | battle

abbrev lookout : Formula Claim := .atom .lookout
abbrev battle : Formula Claim := .atom .battle
def either := lookout.disj battle
def em (p : Formula Claim) := p.disj p.neg

def forecast (b : Evidence) : Claim → Evidence
  | .lookout => .trueOnly
  | .battle => b

/-- The settled disjunct fixes the value of the whole disjunction, even
when the battle has neither support nor counterevidence. -/
theorem compound (b : Evidence) :
    eval (forecast b) either = .trueOnly ∧ Holds (forecast b) (em either) := by
  have h : eval (forecast b) either = .trueOnly := by
    simp [either, lookout, battle, eval, forecast, Evidence.disj, Evidence.trueOnly]
  refine ⟨h, (holds_disj ..).mpr (.inl ?_)⟩
  unfold Holds
  rw [h]
  rfl

/-- The same fact suffices as a premise under FDE. Even if the log is
contested, its positive component still supports the disjunction. -/
theorem from_log : Entails FDE (fun p => p = lookout) (em either) := by
  intro v m
  exact (holds_disj ..).mpr (.inl ((holds_disj ..).mpr (.inl (m.holds _ rfl))))

/-- Transferring excluded middle from the compound to this constituent
fails even with the lookout premise available. -/
theorem open_future :
    Countermodel FDE (pair lookout (em either)) (em battle) (forecast .gap) :=
  ⟨models_pair_iff.mpr ⟨fun _ => trivial, rfl, (compound _).2⟩, Bool.false_ne_true⟩

/-- Resolving the forecast either way restores excluded middle for the
battle. Even a conflict restores it, so it cannot certify a unique outcome. -/
theorem forecast_iff (b : Evidence) :
    Holds (forecast b) (em battle) ↔ b ≠ .gap := by
  rcases b with ⟨t, f⟩
  cases t <;> cases f <;> simp [em, Holds, battle, eval, forecast,
    Evidence.disj, Evidence.neg, Evidence.gap]

/-- With the same settled fact as a conjunct, the compound now tracks
the forecast exactly. -/
theorem conjunction (b : Evidence) :
    eval (forecast b) (lookout.conj battle) = b := by
  simp [eval, forecast, Evidence.conj, Evidence.trueOnly]

end SeaBattle

end Philosophy.Examples.Information
end
