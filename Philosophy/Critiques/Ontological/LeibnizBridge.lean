module

public import Philosophy.Arguments.DivineExistence.Fifth
public import Philosophy.Arguments.DivineExistence.Leibniz

/-!
# Which premise can Leibniz supply to the Fifth Meditation?

Descartes, [Meditation V](https://www.earlymoderntexts.com/assets/pdfs/descartes1641.pdf#page=25)
(AT VII 65–68, Bennett's version, PDF pp. 25–26), locates the necessity
in the nature of the thing. Leibniz, [Quod ens perfectissimum existit](https://monadica.org/t/2184-de-summa-rerum-piece-25-quod-ens)
(1676, A VI,3 no. 81, pp. 578–579, §§6–8 and scholium §§12–13), grants
the conditional and asks whether the idea is possible. The proof below
uses the compatibility argument formalized from the related draft
[no. 80](https://monadica.org/t/2183-de-summa-rerum-piece-24-ens-perfectissimum).

These are modern readings. The interpretations share candidate situations,
individuals and feature names. Only presence and possession need to agree
to translate joint possibility. Which features the idea includes is a
separate issue. Neither author is committed here to a particular table of
possible worlds.
-/

@[expose] public section
namespace Philosophy.Critiques.Ontological.LeibnizBridge

open Philosophy.Arguments.DivineExistence

variable {W I Q : Type} (l : Leibniz.Frame W I Q) (d : Fifth.Model W I Q)

/-- A single instance of the conflict test in `Leibniz.analysis`. -/
def detects (s : Q → Prop) :=
  ¬Leibniz.compatible l s →
    (∃ a b, s a ∧ s b ∧ l.opposed a b) ∨ (∃ a, s a ∧ l.decomposes a)

/-- The test for the full list of perfections has exactly the force of
joint compatibility once positive qualities cannot oppose one another.
Both proposed signs of conflict are already ruled out. -/
theorem full_list_iff (positive : Leibniz.noOpposedPositives l) :
    detects l (Leibniz.perfection l) ↔ Leibniz.compatible l (Leibniz.perfection l) := by
  constructor
  · intro test
    apply Classical.byContradiction
    intro bad
    rcases test bad with ⟨a, b, ha, hb, h⟩ | ⟨_, ha, h⟩
    · exact positive a b ha.1 hb.1 h
    · exact ha.2.2 h
  · exact fun ok bad => (bad ok).elim

/-- The very same witness works for every subcollection. This statement
does not extend the equivalence to collections containing nonperfections. -/
theorem perfection_families_iff (positive : Leibniz.noOpposedPositives l) :
    (∀ s, (∀ q, s q → Leibniz.perfection l q) → detects l s) ↔
      Leibniz.compatible l (Leibniz.perfection l) := by
  constructor
  · exact fun test => (full_list_iff l positive).mp (test _ (fun _ h => h))
  · rintro ⟨w, x, live, all⟩ _ only bad
    exact (bad ⟨w, x, live, fun q h => all q (only q h)⟩).elim

/-- Agreement at each situation. A feature of a nonpresent candidate
does not affect the existence of a joint instance. -/
structure Agreement : Prop where
  presence : ∀ w x, l.present w x ↔ d.existsAt x w
  possession : ∀ w x, l.present w x → ∀ q, l.has q w x ↔ d.holds q x w

/-- This direction is important. Knowing that the idea includes all
perfections leaves open whether the idea asks for something else too. -/
def covered := ∀ q, d.included q → Leibniz.perfection l q

theorem bearer_iff (same : Agreement l d) (w : W) (x : I) :
    Leibniz.bears l d.included w x ↔ Fifth.exemplifies d x w := by
  constructor
  · rintro ⟨live, all⟩
    exact ⟨(same.presence w x).mp live,
      fun q h => (same.possession w x live q).mp (all q h)⟩
  · rintro ⟨live, all⟩
    have here := (same.presence w x).mpr live
    exact ⟨here, fun q h => (same.possession w x here q).mpr (all q h)⟩

/-- Preserve both the possible situation and the individual who bears
all the perfections. No appeal to the thinker's clarity is needed. -/
theorem possible_instance (same : Agreement l d) (cover : covered l d)
    (compatible : Leibniz.compatible l (Leibniz.perfection l)) :
    ∃ w x, Fifth.exemplifies d x w := by
  obtain ⟨w, x, live, all⟩ := compatible
  exact ⟨w, x, (bearer_iff l d same w x).mp ⟨live, fun q h => all q (cover q h)⟩⟩

/-- Discharge the precise conditional in the existing Cartesian proof.
Leibniz's analysis ranges over arbitrary collections of qualities. -/
theorem realization_of_analysis (same : Agreement l d) (cover : covered l d)
    (test : Leibniz.analysis l) (positive : Leibniz.noOpposedPositives l) :
    Fifth.realization d :=
  fun _ => possible_instance l d same cover
    (Leibniz.joint_possibility l test positive (Leibniz.perfection l) (fun _ h => h))

/-- The Cartesian argument supplies the move from a possible instance
to one and the same bearer in every situation. -/
theorem common_bearer (same : Agreement l d) (cover : covered l d)
    (test : Leibniz.analysis l) (positive : Leibniz.noOpposedPositives l)
    (meaning : Fifth.semantics d) (supreme : Fifth.supreme d)
    (perfect : Fifth.existencePerfect d) (clear : d.clear) (essential : Fifth.essential d) :
    ∃ x, ∀ w, Fifth.exemplifies d x w :=
  Fifth.common_bearer d meaning supreme perfect clear
    (realization_of_analysis l d same cover test positive) essential

/-- A shared interpretation for testing the role of the feature list.
Clarity is asserted in both controls to test the claimed implication. -/
def reading (contents : Q → Prop) : Fifth.Model W I Q where
  actual := l.here
  existsAt := fun x w => l.present w x
  holds := fun q x w => l.has q w x
  perfection := Leibniz.perfection l
  included := contents
  necessaryExistence := l.existence
  clear := True

theorem reading_agrees (contents : Q → Prop) : Agreement l (reading l contents) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/- In the existing two-world example both candidates always exist.
One has wisdom, the other ignorance. The positive reading omits ignorance
and the negative control adds it, keeping everything else fixed. -/

open Leibniz.Quality

abbrev frame := Leibniz.exampleFrame true
def exactIdea := reading frame (Leibniz.perfection frame)
def extraIdea := reading frame (fun _ => True)

/-- All Cartesian assumptions other than the disputed premise. -/
def remaining :=
  Fifth.semantics d ∧ Fifth.supreme d ∧ Fifth.existencePerfect d ∧ d.clear ∧ Fifth.essential d

theorem shared_conditions (contents : Leibniz.Quality → Prop)
    (all : ∀ q, Leibniz.perfection frame q → contents q) : remaining (reading frame contents) := by
  refine ⟨fun _ _ => ⟨fun _ _ => .inr (.inr rfl), fun h => h _⟩, all,
    (Leibniz.example_shared_premises true).2.1, trivial, ?_⟩
  intro x w instanceAt v live
  refine ⟨live, ?_⟩
  intro q h
  cases q with
  | being => exact live
  | wisdom => exact instanceAt.2 _ h
  | ignorance => exact instanceAt.2 _ h

theorem success :
    Agreement frame exactIdea ∧ covered frame exactIdea ∧ remaining exactIdea ∧
    Leibniz.analysis frame ∧ Leibniz.noOpposedPositives frame ∧
    Fifth.realization exactIdea ∧ ∃ x, ∀ w, Fifth.exemplifies exactIdea x w := by
  have same : Agreement frame exactIdea := reading_agrees frame _
  have cover : covered frame exactIdea := fun _ h => h
  have rest : remaining exactIdea := shared_conditions _ (fun _ h => h)
  have test := Leibniz.example_analysis true
  have pos := (Leibniz.example_shared_premises true).1
  refine ⟨same, cover, rest, test, pos,
    realization_of_analysis frame exactIdea same cover test pos, ?_⟩
  obtain ⟨meaning, supreme, perfect, clear, essential⟩ := rest
  exact common_bearer frame exactIdea same cover test pos meaning supreme perfect clear essential

/-- Even adding a feature that has a bearer of its own can defeat
realization. The test concerns the scope of the compatibility result.
It does not ascribe the enlarged idea to Descartes. -/
theorem extra_feature :
    Agreement frame extraIdea ∧ ¬covered frame extraIdea ∧ remaining extraIdea ∧
    Leibniz.analysis frame ∧ Leibniz.noOpposedPositives frame ∧
    Leibniz.compatible frame (Leibniz.perfection frame) ∧
    (∀ q, extraIdea.included q → ∃ x w, extraIdea.existsAt x w ∧ extraIdea.holds q x w) ∧
    ¬Fifth.realization extraIdea ∧ ¬Fifth.actualInstance extraIdea := by
  have test := Leibniz.example_analysis true
  have pos := (Leibniz.example_shared_premises true).1
  have none : ¬ ∃ w x, Fifth.exemplifies extraIdea x w := by
    rintro ⟨_, x, _, all⟩
    have wise : x = true := all wisdom trivial
    have ignorant : x = false := all ignorance trivial
    exact Bool.noConfusion (wise.symm.trans ignorant)
  refine ⟨reading_agrees frame _, fun c => (c ignorance trivial).1 rfl,
    shared_conditions _ (fun _ _ => trivial), test, pos,
    Leibniz.joint_possibility frame test pos _ (fun _ h => h), ?_,
    fun r => none (r trivial), fun h => none ⟨extraIdea.actual, h⟩⟩
  intro q _
  cases q with
  | being => exact ⟨false, false, .inl rfl, .inl rfl⟩
  | wisdom => exact ⟨true, false, .inr (.inr rfl), rfl⟩
  | ignorance => exact ⟨false, false, .inl rfl, rfl⟩

/-- Read the existence quality as presence here and now. Change only
the presence of the wise candidate in the actual world. The compatibility
proof still supplies a possible instance at the alternative world.
What fails is the interpretation of this quality as existence everywhere. -/
theorem ordinary_presence :
    let f := Leibniz.exampleFrame false
    let m := reading f (Leibniz.perfection f)
    Agreement f m ∧ covered f m ∧ Leibniz.analysis f ∧ Leibniz.noOpposedPositives f ∧
    Fifth.supreme m ∧ Fifth.existencePerfect m ∧ m.clear ∧ Fifth.essential m ∧
    Fifth.realization m ∧ Fifth.exemplifies m true true ∧
    ¬Fifth.semantics m ∧ ¬Fifth.actualInstance m := by
  intro f m
  have same : Agreement f m := reading_agrees f _
  have cover : covered f m := fun _ h => h
  obtain ⟨test, pos, perfect, _, _, _, no⟩ := Leibniz.countermodel_without_existence_bridge
  refine ⟨same, cover, test, pos, fun _ h => h, perfect, trivial, ?_,
    realization_of_analysis f m same cover test pos, ?_, ?_, ?_⟩
  · intro x w h v live
    refine ⟨live, ?_⟩
    intro q hq
    cases q with
    | being => exact live
    | wisdom => exact h.2 _ hq
    | ignorance => exact h.2 _ hq
  · refine ⟨.inr (.inl rfl), ?_⟩
    intro q hq
    cases q with
    | being => exact .inr (.inl rfl)
    | wisdom => rfl
    | ignorance => exact (hq.1 rfl).elim
  · intro meaning
    have bad := (meaning true true).mp (.inr (.inl rfl)) false
    simp [m, reading, f, Leibniz.exampleFrame, Leibniz.live] at bad
  · rintro ⟨x, h⟩
    exact no ⟨x, (bearer_iff f m same m.actual x).mpr h⟩

end Philosophy.Critiques.Ontological.LeibnizBridge
end
