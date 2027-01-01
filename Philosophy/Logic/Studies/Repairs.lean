module

public import Philosophy.Examples.Parcel
public import Philosophy.Logic.Studies.Consistency
public import Philosophy.Logic.Studies.MinimalLP
public import Philosophy.Logic.Studies.WeakKleene

/-!
# What can a second scan undo?

Compare three ways of recovering some classical inferences. Require consistency
of each whole premise in LP°, prefer LP models with fewer conflicts by inclusion,
or require true premises in Bochvar's weak Kleene logic. The imported studies
give the sources for each treatment. The comparison is our own.

The premises and goals here belong to the same constant-free language.
Consistency certificates are added outside that language. The existence
of a minimal model is verified separately in each of the parcel cases.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Repairs
open Philosophy.Logic.Bilateral
open Consistency (checked satisfies follows embed)
open MinimalLP (Minimal Consequence)
open WeakKleene (B3)

variable {α : Type}

/-- Consistency of each premise, including compounds. -/
def Certified (Γ : Premises α) (p : Formula α) :=
  follows (checked Γ Γ) (embed p)

theorem certification (Γ : Premises α) (p : Formula α) :
    Certified Γ p ↔ Entails Bivalent Γ p :=
  (Consistency.classical_recovery Γ p).trans classical_iff_boolean.symm

theorem feasible_iff (Γ : Premises α) :
    (∃ v, satisfies v (checked Γ Γ)) ↔ Satisfiable Bivalent Γ := by
  constructor
  · rintro ⟨v, m⟩
    obtain ⟨w, hw, _⟩ := Consistency.extract m
    exact ⟨w, hw⟩
  exact fun h => h.imp fun _ m => Consistency.certify m

theorem boolean_model (Γ : Premises α) :
    WeakKleene.BooleanModelExists Γ ↔ Satisfiable Bivalent Γ := by
  constructor
  · rintro ⟨b, h⟩
    exact ⟨Evidence.ofBool ∘ b, fun _ => rfl, fun p hp => (holds_of_bool ..).mpr (h p hp)⟩
  rintro ⟨v, m⟩
  refine ⟨Evidence.positive ∘ v, fun p hp => (holds_of_bool ..).mp ?_⟩
  rw [← bivalent_assignment v m.admissible]
  exact m.holds p hp

/-- Given satisfiability, vocabulary is the only further obstacle when
passing from a certified inference to Bochvar's truth preservation. -/
theorem vocabulary (Γ : Premises α) (p : Formula α) :
    B3 Γ p ↔ Certified Γ p ∧
      ((∃ v, satisfies v (checked Γ Γ)) → ∀ a, p.Occurs a → WeakKleene.occursIn a Γ) := by
  rw [WeakKleene.b3_iff, boolean_model, feasible_iff, certification, classical_iff_boolean]

/-- With classically impossible premises the two methods still agree
on all goals exactly when every minimal model assigns both signs everywhere.
The condition is vacuous if there are no minimal models. -/
theorem agreement (Γ : Premises α) :
    (∀ p, Certified Γ p ↔ Consequence Γ p) ↔
      Satisfiable Bivalent Γ ∨ ∀ v, Minimal Γ v → ∀ a, v a = Evidence.glut := by
  by_cases sat : Satisfiable Bivalent Γ
  · exact iff_of_true (fun p => (certification Γ p).trans
      (MinimalLP.classical_recovery sat).symm) (.inl sat)
  have all (p : Formula α) : Certified Γ p :=
    (certification Γ p).mpr fun v h => (sat ⟨v, h⟩).elim
  constructor
  · intro h
    refine .inr fun v m a => MinimalLP.glut ?_ ?_
    · exact (h (.atom a)).mp (all _) v m
    · exact (h (.neg (.atom a))).mp (all _) v m
  intro h p
  refine iff_of_true (all p) (fun v m => ?_)
  have eq : v = fun _ => Evidence.glut := funext (h.resolve_left sat v m)
  unfold Holds
  rw [eq, eval_fixed _ rfl]
  rfl

namespace Scans
open Philosophy.Examples.Paradox.Parcel
open Philosophy.Examples.Parcel (feasible classical_answers lp_answers)

/-- One more positive scan at north. The negative scan stays on file. -/
def update : Premises Depot := fun p => p = north ∨ reports p

theorem before :
    (∃ v, satisfies v (checked reports reports)) ∧
    (∃ v, Minimal reports v) ∧
    Certified reports south ∧ Consequence reports south ∧
    B3 reports south ∧ ¬Entails LP reports south := by
  have sat : Satisfiable Bivalent reports := feasible ⟨rfl, rfl⟩
  have cert := (certification reports south).mpr classical_answers.2
  have someMin : ∃ v, Minimal reports v := sat.imp fun _ h => MinimalLP.classical_minimal h
  refine ⟨(feasible_iff reports).mpr sat, someMin,
    cert, ((agreement reports).mpr (.inl sat) south).mp cert,
    (vocabulary ..).mpr ⟨cert, ?_⟩, lp_answers.2⟩
  intro _ a ha
  exact ⟨north.disj south, .inl rfl, .inr ha⟩

/-- The same assignment that defeated ordinary LP before the update
is now minimal. Every rival must keep both signs at north. -/
theorem surviving : Minimal update conflicting := by
  refine ⟨⟨counterexample.models.admissible, ?_⟩, ?_⟩
  · rintro p (rfl | h)
    · rfl
    exact counterexample.models.holds p h
  rintro v m ⟨_, a, clash, removed⟩
  cases a with
  | north =>
    apply removed
    exact MinimalLP.glut (m.holds north (.inl rfl)) (m.holds north.neg (.inr (.inr rfl)))
  | south => contradiction

theorem impossible : ¬Satisfiable Bivalent update := by
  rintro ⟨v, m⟩
  apply ((bivalent_iff _).mp (m.admissible .north)).2
  exact ⟨m.holds north (.inl rfl), m.holds north.neg (.inr (.inr rfl))⟩

/-- The checked and B₃ arguments become vacuous. The minimal LP
inference is withdrawn, even with the same two atoms and old reports. -/
theorem after :
    (¬∃ v, satisfies v (checked update update)) ∧
    (¬∃ d b, ∀ p, update p → WeakKleene.value d b p = some true) ∧
    (∀ p, Certified update p ∧ B3 update p) ∧
    ¬Consequence update south := by
  have dead := mt (feasible_iff update).mp impossible
  refine ⟨dead, ?_, ?_, fun h => counterexample.fails (h _ surviving)⟩
  · rintro ⟨d,b,h⟩
    exact impossible ((boolean_model update).mp
      ⟨b, fun p hp => ((WeakKleene.true_iff ..).mp (h p hp)).2⟩)
  intro p
  have cert : Certified update p := fun v h => (dead ⟨v,h⟩).elim
  exact ⟨cert, (vocabulary ..).mpr ⟨cert, fun h => (dead h).elim⟩⟩

end Scans
end Philosophy.Logic.Studies.Repairs
end
