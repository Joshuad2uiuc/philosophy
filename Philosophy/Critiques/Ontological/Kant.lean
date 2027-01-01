module

public import Philosophy.Arguments.DivineExistence.Anselm
public import Philosophy.Arguments.DivineExistence.Fifth
public import Philosophy.Arguments.DivineExistence.Leibniz
public import Philosophy.Arguments.Ontological.ScottKB

/-!
# Two readings of Kant's objection to ontological proofs

Kant, *Critique of Pure Reason*, A592/B620–A602/B630. The first reading
tests whether the description survives withholding instances. The second
asks whether existence changes descriptive content. We keep the existing
proofs' own meanings of a bearer. Neither a member of a Lean type nor a
content that one can picture counts automatically as an actual instance.

The tests on Anselm and Scott are retrospective. The treatments of Descartes
and Leibniz target specific modern reconstructions of the Fifth Meditation
and *Ens perfectissimum existit* (1676), A VI,3 no. 80. These tests use the
distinction between two objections discussed by Ian Proops, *Kant on the
Ontological Argument*, and leave epistemic justification open.
-/

@[expose] public section
namespace Philosophy.Critiques.Ontological.Kant

open Philosophy.Arguments.DivineExistence
open Philosophy.Arguments.Ontological.ScottKB

namespace Cancellation

section
open Anselm

/-- Withdraw just the instances of one content. Even the picture of it
remains unchanged. -/
def withdraw {C I S : Type} (m : Reading C I S) (top : C) : Reading C I S :=
  { m with actual := fun i c => m.actual i c ∧ c ≠ top }

theorem withdrawal_cost {C I S : Type} (m : Reading C I S) (c : C) (h : Maximal m c)
    (pictures : Envision (withdraw m c)) : ¬RealityRank (withdraw m c) := by
  intro rank
  obtain ⟨_, _, ne⟩ := realized_of_maximal (withdraw m c) pictures rank (c := c) h
  exact ne rfl

/-- The Proslogion II comparison is an extra premise. Grasp, picturing
and even the distinct comparison of III survive the withdrawal. -/
theorem anselm :
    let m := exampleReading false false
    let n := withdraw m true
    Envision m ∧ RealityRank m ∧ Realized m true ∧
    n.understands ∧ Grasp n ∧ Maximal n true ∧ Envision n ∧
    StableCandidate n ∧ AbsenceRank n ∧ ¬CanDeny n true ∧
    ¬RealityRank n ∧ ¬Realized n true := by
  intro m n
  obtain ⟨heard, grasp, picture, rank, stable, compare, ⟨top, _, deny⟩, _⟩ := joint_model
  have other : Envision n := by
    intro c _ _
    exact ⟨!c, trivial, by change (!c) ≠ c; cases c <;> decide, true, trivial, !c, rfl, .inl rfl⟩
  exact ⟨picture, rank, realized_of_maximal m picture rank top, heard, grasp, top, other,
    stable, compare, deny, withdrawal_cost m true top other, fun ⟨_, _, ne⟩ => ne rfl⟩

end

section
open Fifth

/-- Equivalence relative to the other premises does not establish that
the two claims have the same justification. -/
theorem realization_iff {W I F : Type} (m : Model W I F) (meaning : semantics m)
    (all : supreme m) (perfect : existencePerfect m) (clear : m.clear)
    (stable : essential m) : realization m ↔ actualInstance m := by
  refine ⟨fun possible =>
    (actual_and_necessary_instances m meaning all perfect clear possible stable).1, ?_⟩
  rintro ⟨x, h⟩ _
  exact ⟨m.actual, x, h⟩

/-- The two scenes have exactly the same list of included perfections.
Even separate exemplification does not provide a single joint bearer. -/
theorem descartes :
    inhabited.included = divided.included ∧
    semantics divided ∧ supreme divided ∧ existencePerfect divided ∧
    divided.clear ∧ essential divided ∧
    (∀ f, divided.perfection f → ∃ x w, divided.existsAt x w ∧ divided.holds f x w) ∧
    (realization divided ↔ actualInstance divided) ∧ ¬realization divided ∧
    ¬actualInstance divided ∧ realization inhabited ∧ actualInstance inhabited := by
  obtain ⟨meaning, all, perfect, clear, stable, each, no, absent, _⟩ :=
    countermodel_without_realization
  obtain ⟨m, a, p, c, yes, s, _⟩ := Fifth.joint_model
  exact ⟨rfl, meaning, all, perfect, clear, stable, each,
    realization_iff _ meaning all perfect clear stable, no, absent, yes,
    (realization_iff _ m a p c s).mp yes⟩

end

section
open Leibniz

/-- Every finite level has a candidate. The switch admits or excludes
the extra candidate bearing all levels. Level zero represents existence.
The interpretation of every other quality is unchanged. -/
def levels (admit : Bool) : Frame Unit (Option Nat) Nat where
  here := ()
  present _ x := x ≠ none ∨ admit = true
  has q _ x := match x with
    | some n => q ≤ n
    | none => q ≠ 0 ∨ admit = true
  positive _ := True
  unlimited _ := True
  decomposes _ := False
  opposed _ _ := False
  existence := 0

theorem finite_levels (b : Bool) (qualities : List Nat) :
    compatible (levels b) (fun q => q ∈ qualities) := by
  have bound : ∃ n : Nat, ∀ q ∈ qualities, q ≤ n := by
    induction qualities with
    | nil => exact ⟨0, by simp⟩
    | cons q qs ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max q n, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hn i h) (Nat.le_max_right _ _)
  obtain ⟨n, hn⟩ := bound
  exact ⟨(), some n, .inl (by simp), hn⟩

theorem shared (b : Bool) :
    noOpposedPositives (levels b) ∧ (∀ q, perfection (levels b) q) ∧
    existenceBridge (levels b) ∧ stability (levels b) := by
  exact ⟨fun _ _ _ _ => id, fun _ => ⟨trivial, trivial, id⟩, fun _ _ h _ => h,
    fun _ _ _ _ _ _ => id⟩

/-- Test the scope of "any number" in no. 80, step 13. Passing *all*
finite tests still does not give the unrestricted analysis premise. -/
theorem leibniz :
    (∀ qs : List Nat, compatible (levels false) (fun q => q ∈ qs)) ∧
    noOpposedPositives (levels false) ∧ (∀ q, perfection (levels false) q) ∧
    existenceBridge (levels false) ∧ stability (levels false) ∧
    ¬compatible (levels false) (perfection (levels false)) ∧
    ¬analysis (levels false) ∧ ¬actual (levels false) ∧
    analysis (levels true) ∧ actual (levels true) := by
  obtain ⟨pos, perfect, bridge, stable⟩ := shared false
  have miss : ¬compatible (levels false) (perfection (levels false)) := by
    rintro ⟨_, x, live, h⟩
    cases x with
    | none => exact live.elim (fun n => n rfl) Bool.false_ne_true
    | some n => exact (Nat.not_succ_le_self n) (h (n+1) (perfect _))
  have full : analysis (levels true) := by
    intro _ bad
    exact (bad ⟨(), none, .inr rfl, fun _ _ => .inr rfl⟩).elim
  obtain ⟨p, e, b, s⟩ := shared true
  exact ⟨finite_levels false, pos, perfect, bridge, stable, miss,
    fun test => miss (joint_possibility _ test pos _ (fun _ h => h)),
    fun ⟨x, h⟩ => miss ⟨(), x, h⟩, full, actual_of_analysis _ full p (e _) b s⟩

end

section

/-- Under these independent background clauses the disputed A3 is
equivalent to the claim that Godlikeness has a possible bearer everywhere.
A5 is absent in both directions. -/
theorem possible_iff {W I : Type} {r : Access W} {p : Positive W I}
    (a : A1a p) (b : A1b p) (c : A2 r p) (d : A4 r p) (sym : B r) :
    A3 p ↔ valid (dia r (ex (G p))) := by
  refine ⟨godlike_possible a c, ?_⟩
  intro h w
  obtain ⟨v, edge, x, gx⟩ := h w
  have pos : p (G p) v :=
    Classical.byContradiction fun hn => gx (neg (G p)) (b _ _ hn) gx
  exact d _ v pos w (sym _ _ edge)

open Tests in
/-- Scott's G remains defined in the majority model. Each positive
property has a possible instance. A joint instance fails without A3.
With all the axioms in force, cancellation need not be available. -/
theorem scott :
    A1a majority ∧ A1b majority ∧ A2 Eq majority ∧ A4 Eq majority ∧ A5 Eq majority ∧
    B (@Eq Unit) ∧
    (∀ q w, majority q w → dia Eq (ex q) w) ∧
    ¬A3 majority ∧ ¬valid (dia Eq (ex (G majority))) ∧
    (¬∃ x, G majority x ()) ∧
    ∃ p : Positive Unit Unit, Scott Eq p ∧ valid (ex (G p)) := by
  obtain ⟨a, b, c, no, d, e, sym, _⟩ := omit_a3
  obtain ⟨yes, back⟩ := singleton_model
  exact ⟨a, b, c, d, e, sym, positive_possible a c, no,
    fun h => no ((possible_iff a b c d sym).mpr h),
    fun ⟨x, gx⟩ => majority_no_g x gx, _, yes, godlike_exists yes back⟩

end
end Cancellation

/-!
## Does the purported feature add anything?

A descriptive test for Anselm and a modal division test for properties.
For the latter compare N. Stang, *Kant's Modal Metaphysics*, §1.6, and
R. M. Bader, *Real predicates and existential judgements*, §2.1. This
tests a disputed reading of determination. It is no definition of the
positive properties or perfections in the earlier arguments.
-/
namespace Determination

/-- Among present bearers of one concept, a feature can be possessed
and can be lacked. The two possibilities may be at different worlds. -/
def divides {W I : Type} (r : Access W) (e c f : Property W I) (w : W) :=
  (∃ v x, r w v ∧ e x v ∧ c x v ∧ f x v) ∧
  (∃ v x, r w v ∧ e x v ∧ c x v ∧ ¬ f x v)

theorem bare {W I : Type} (r : Access W) (e c : Property W I) (w : W) :
    ¬divides r e c e w := by
  rintro ⟨_, _, _, _, live, _, missing⟩
  exact missing live

section
open Anselm

def faithful {C I S K : Type} (m : Reading C I S) (content : C → K) :=
  ∀ d c, m.counterpart d c → content d = content c

def ranksByContent {C I S K : Type} (m : Reading C I S) (content : C → K) :=
  ∀ d c, content d = content c → ¬m.greater d c

/-- Compare Conceivability.Exchange.parity. We state the test directly
for the separate contents and instances of DivineExistence.Anselm. -/
theorem rank_cost {C I S K : Type} (m : Reading C I S) (content : C → K)
    (same : faithful m content) (tied : ranksByContent m content)
    (picture : Envision m) :
    RealityRank m ↔ ∀ c, m.conceivable c → Realized m c := by
  constructor
  · intro rank c available
    apply Classical.byContradiction
    intro no
    obtain ⟨d, hd, pair, seen⟩ := picture c available no
    exact tied d c (same d c pair) (rank c d available no hd pair seen)
  · exact fun h c _ hc no => (no (h c hc)).elim

/-- Both presentations describe the same amount. Compare a tie on that
content with the original ranking of the two presentations. -/
def face (_ : Bool) : Nat := 100
def tiedReading : Reading Bool Bool Bool :=
  { exampleReading false false with greater := fun d c => face c < face d }

theorem anselm :
    let m := exampleReading false false
    faithful m face ∧ faithful tiedReading face ∧
    Envision tiedReading ∧ ranksByContent tiedReading face ∧
    Maximal tiedReading false ∧ ¬Realized tiedReading false ∧
    ¬RealityRank tiedReading ∧ ¬ranksByContent m face ∧
    RealityRank m ∧ Maximal m true ∧ Realized m true := by
  intro m
  obtain ⟨_, _, picture, rank, _, _, ⟨top, _, _⟩, _, no, _⟩ := Anselm.joint_model
  have tie : ranksByContent tiedReading face := fun _ _ _ => Nat.lt_irrefl 100
  have same : faithful tiedReading face := fun _ _ _ => rfl
  exact ⟨fun _ _ _ => rfl, same, picture, tie, ⟨trivial, fun _ _ => Nat.lt_irrefl 100⟩,
    no, fun h => no ((rank_cost tiedReading face same tie picture).mp h false trivial),
    fun h => h true false rfl ⟨rfl, rfl⟩, rank, top, realized_of_maximal m picture rank top⟩

end

section
open Fifth
variable {W I F : Type}

/-- Keep the existence guard and every feature except the disputed one. -/
def qualitative (m : Model W I F) (x : I) (w : W) :=
  m.existsAt x w ∧ ∀ f, m.included f → f ≠ m.necessaryExistence → m.holds f x w

theorem remove_feature (m : Model W I F) (meaning : semantics m)
    (all : supreme m) (perfect : existencePerfect m) (x : I) (w : W) :
    exemplifies m x w ↔ qualitative m x w ∧ ∀ v, m.existsAt x v := by
  refine ⟨fun hx => ⟨⟨hx.1, fun f h _ => hx.2 f h⟩,
    exists_everywhere_of_exemplifies m meaning all perfect hx⟩, ?_⟩
  rintro ⟨⟨live, holds⟩, stays⟩
  refine ⟨live, ?_⟩
  intro f hf
  by_cases eq : f = m.necessaryExistence
  · subst f
    exact (meaning x w).mpr stays
  · exact holds f hf eq

/-- In this scene both individuals have wisdom. At the second world both
are present, yet only the first is present at every world. -/
def wise : Model Bool Bool Bool := scene false (fun _ _ => True) true

theorem wise_premises :
    semantics wise ∧ supreme wise ∧ existencePerfect wise ∧
    wise.clear ∧ realization wise ∧ essential wise := by
  unfold semantics supreme existencePerfect realization essential exemplifies wise scene
  simp [Bool.forall_bool]

/-- Bare presence cannot divide live bearers of the idea. The property
in the Fifth Meditation reconstruction can. The possibility premise
is satisfied by a bearer and the original conclusion follows. -/
theorem descartes :
    ¬divides (fun _ _ => True) wise.existsAt (qualitative wise) wise.existsAt false ∧
    divides (fun _ _ => True) wise.existsAt (qualitative wise)
      (wise.holds wise.necessaryExistence) false ∧
    qualitative wise true true ∧ ¬exemplifies wise true true ∧
    actualInstance wise ∧ necessaryInstance wise := by
  obtain ⟨meaning, all, perfect, clear, possible, stable⟩ := wise_premises
  have q (x : Bool) : qualitative wise x true := by
    refine ⟨.inr (.inl rfl), ?_⟩
    intro f _ ne
    cases f
    · trivial
    · exact (ne rfl).elim
  refine ⟨bare _ _ _ _, ⟨⟨true, false, trivial, (q false).1, q false, .inl rfl⟩,
    ⟨true, true, trivial, (q true).1, q true, ?_⟩⟩, q true, ?_,
    actual_and_necessary_instances wise meaning all perfect clear possible stable⟩
  · simp [wise, scene]
  · rw [remove_feature _ meaning all perfect]
    intro h
    have missing := h.2 false
    simp [wise, scene] at missing

end

section
open Leibniz
variable {W I Q : Type}

/-- For a world-relative reading of the existence quality the bridge
amounts to requiring every possible individual to be present here. -/
theorem bridge_cost (m : Frame W I Q)
    (bareReading : ∀ w x, m.has m.existence w x ↔ m.present w x) :
    existenceBridge m ↔ ∀ w x, m.present w x → m.present m.here x :=
  ⟨fun h w x live => h w x live ((bareReading w x).mpr live),
   fun h w x live _ => h w x live⟩

/-- Withhold the quality from the list of requirements on a bearer.
On the bare reading this cannot affect which individuals qualify. -/
theorem remove_being (m : Frame W I Q)
    (bareReading : ∀ w x, m.has m.existence w x ↔ m.present w x)
    (s : Q → Prop) (w : W) (x : I) :
    bears m s w x ↔ bears m (fun q => s q ∧ q ≠ m.existence) w x := by
  refine ⟨fun h => ⟨h.1, fun q hq => h.2 q hq.1⟩, ?_⟩
  rintro ⟨live, rest⟩
  refine ⟨live, ?_⟩
  intro q hq
  by_cases eq : q = m.existence
  · subst q
    exact (bareReading _ _).mpr live
  · exact rest q ⟨hq, eq⟩

/-- The bare quality is redundant in both original examples. One has
an actual instance and the other only a possible instance. -/
theorem leibniz :
    (∀ b w x, bears (exampleFrame b) (perfection (exampleFrame b)) w x ↔
      bears (exampleFrame b)
        (fun q => perfection (exampleFrame b) q ∧ q ≠ Quality.being) w x) ∧
    (∀ b, existenceBridge (exampleFrame b) ↔
      ∀ w x, (exampleFrame b).present w x → (exampleFrame b).present false x) ∧
    analysis (exampleFrame false) ∧ perfection (exampleFrame false) Quality.being ∧
    compatible (exampleFrame false) (perfection (exampleFrame false)) ∧
    ¬existenceBridge (exampleFrame false) ∧ ¬actual (exampleFrame false) ∧
    assumptions (exampleFrame true) ∧ actual (exampleFrame true) := by
  obtain ⟨test, _, ep, _, possible, fail, absent⟩ := countermodel_without_existence_bridge
  exact ⟨fun b => remove_being _ (fun _ _ => Iff.rfl) _,
    fun b => bridge_cost _ (fun _ _ => Iff.rfl), test, ep, possible, fail, absent,
    Leibniz.joint_model.1, Leibniz.joint_model.2.1⟩
end

section

/-- With unrestricted properties Scott's NE already reduces to a
condition on the successors of the world. Symmetry makes even two
successors with differing verdicts impossible. -/
theorem no_modal_division {W I : Type} {r : Access W} (sym : B r)
    (e c : Property W I) (w : W) : ¬divides r e c (NE r) w := by
  rintro ⟨⟨v, x, toV, _, _, yes⟩, ⟨u, y, toU, _, _, no⟩⟩
  have isolated := (ne_iff _ _ _).mp yes
  have eq : v = w := isolated w (sym w v toV)
  subst v
  have eq : w = u := isolated u toU
  subst u
  exact no ((ne_iff _ _ _).mpr isolated)

open Tests in
/-- On the directed model the only individual has NE at one accessible
world and lacks it at the other. The positive symmetric model still has
an instance, though NE makes no such division. -/
theorem scott :
    Scott directed anchor ∧ ¬B directed ∧
    divides directed (fun _ _ => True) (fun _ _ => True) (NE directed : Property Bool Unit) false ∧
    ¬valid (ex (G anchor)) ∧
    ∃ p : Positive Unit Unit, Scott Eq p ∧ B (@Eq Unit) ∧
      (∀ e c : Property Unit Unit, ¬divides Eq e c (NE Eq) ()) ∧
      valid (ex (G p)) := by
  obtain ⟨sc, asym, _, _, _, no, _⟩ := omit_b
  obtain ⟨yes, sym⟩ := singleton_model
  refine ⟨sc, asym, ⟨⟨true, (), .inl rfl, trivial, trivial, ?_⟩,
    ⟨false, (), .inl rfl, trivial, trivial, ?_⟩⟩, no,
    _, yes, sym, fun e c => no_modal_division sym e c (), godlike_exists yes sym⟩
  · exact sc.a5 true
  · exact fun ne => Bool.false_ne_true ((ne_iff _ _ _).mp ne true (.inl rfl))

end
end Determination
end Philosophy.Critiques.Ontological.Kant
end
