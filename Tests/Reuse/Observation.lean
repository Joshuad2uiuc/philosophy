module

import Philosophy.Logic.Observation.Basic
import Philosophy.Logic.Observation.Value
import Philosophy.Arguments.AnomalousMonism.Reconstruction
import Philosophy.Arguments.Bat.Reconstruction
import Philosophy.Arguments.Becoming.Reconstruction
import Philosophy.Arguments.Chariot.Reconstruction
import Philosophy.Arguments.ConsequenceArgument.Reconstruction
import Philosophy.Arguments.Dream.Reconstruction
import Philosophy.Arguments.EssentialIndexical.Reconstruction
import Philosophy.Arguments.ExperienceMachine.Reconstruction
import Philosophy.Arguments.ExtendedMind.Reconstruction
import Philosophy.Arguments.FalsePromising.Reconstruction
import Philosophy.Arguments.Fission.Comparison
import Philosophy.Arguments.FreeSpeech.Reconstruction
import Philosophy.Arguments.Mary.Reconstruction
import Philosophy.Arguments.MultipleRealizability.Reconstruction
import Philosophy.Arguments.PrivateLanguage.Reconstruction
import Philosophy.Arguments.TwinEarth.Reconstruction
import Philosophy.Arguments.Zombies.Reconstruction
import Philosophy.Critiques.Bulgakov.Judgment

/-!
# What survives forgetting information?

A view forgets distinctions between inputs. Claims can descend by taking an
existential image. A total decoder for arbitrary values also has to return a
value on inputs that never occur.
-/

namespace Reuse.Observation
open Philosophy.Arguments Philosophy.Critiques
open ConsequenceArgument.Reconstruction.Levels

variable {X A B : Type} (view : X → A) (p : X → Prop) (value : X → B)

-- In the consequence argument's vocabulary, using the chariot proof.
example : Descends view p ↔ ∀ x y, view x = view y → (p x ↔ p y) :=
  Chariot.Reconstruction.designation_iff view p

example : MultipleRealizability.Reconstruction.unions view p ↔ Descends view p := Iff.rfl

-- The dream study writes the biconditional in the opposite order.
example : Dream.Reconstruction.Discriminable view p ↔ Descends view p :=
  ⟨fun ⟨q, h⟩ => ⟨q, fun x => (h x).symm⟩, fun ⟨q, h⟩ => ⟨q, fun x => (h x).symm⟩⟩

-- One-way preservation in Multiple Realizability suffices because equality of labels is symmetric.
example : MultipleRealizability.Reconstruction.Homogeneous p view ↔ Descends view p := by
  rw [descends_iff_constant]
  exact ⟨fun h x y e => ⟨h x y e, h y x e.symm⟩, fun h x y e => (h x y e).mp⟩

-- Test a belief attribution one content at a time.
example (b : X → B → Prop) :
    ExtendedMind.Reconstruction.Parity view b ↔ ∀ c, Descends view (fun x => b x c) := by
  simp only [descends_iff_constant]
  exact ⟨fun h c x y e => h x y e c, fun h x y e c => h c x y e⟩

-- A binary comparison descends along the product of two views.
open ExperienceMachine.Reconstruction in
example (v : Outlook X) :
    ExperienceOnly v view ↔
      Descends (fun z : X × X => (view z.1, view z.2)) (fun z => v.ranks z.1 z.2) :=
  ⟨fun ⟨r, h⟩ => ⟨fun z => r z.1 z.2, fun z => h z.1 z.2⟩,
   fun ⟨q, h⟩ => ⟨fun x y => q (x, y), fun x y => h (x, y)⟩⟩

-- The centered case fixes the world first and ranges over its allowed centers.
open EssentialIndexical.Reconstruction in
example (works allowed : State X B) (tag : X → B → A) :
    Resolves works allowed tag ↔
      ∀ w, Mary.Reconstruction.FixedByPhysics (tag w) (allowed w) (works w) :=
  ⟨fun h w c d hc hd e => ⟨h w c d hc hd e, h w d c hd hc e.symm⟩,
    fun h w c d hc hd e => (h w c d hc hd e).mp⟩

-- An offer, lender and borrower must be fixed before testing signal dependence.
open FalsePromising.Reconstruction in
example {P : Type} (signal : Signal X P A) (pay : Market.Transfer X P) :
    Market.signalBased signal pay ↔
      ∀ i b offer, Descends (signal i) (fun x => pay offer i x b) := by
  simp only [descends_iff_constant]
  exact ⟨fun h i b offer x y e => h i x y e b offer, fun h i x y e b offer => h i b offer x y e⟩

-- Here the inputs are possible equivalence relations. A record sees only the
-- training judgments relative to the sample.
example (sample x : X) (trained : X → Prop) :
    PrivateLanguage.Reconstruction.FixedBy sample trained x ↔
      Descends (fun r : {r : X → X → Prop // Equivalence r} =>
        fun t : Subtype trained => r.val sample t.val) (fun r => r.val sample x) := by
  rw [descends_iff_constant]
  constructor
  · intro h r s e
    exact h _ _ r.property s.property (fun t ht => iff_of_eq (congrFun e ⟨t, ht⟩))
  · intro h r s hr hs e
    exact h ⟨r, hr⟩ ⟨s, hs⟩ (funext fun t => propext (e t.val t.property))

-- The constraint in Mary only quantifies over the possible cases.
example (possible : X → Prop) :
    Mary.Reconstruction.FixedByPhysics view possible p ↔
      Descends (fun x : Subtype possible => view x.val) (fun x => p x.val) := by
  rw [descends_iff_constant]
  exact ⟨fun h x y => h _ _ x.property y.property,
    fun h x y hx hy => h ⟨x, hx⟩ ⟨y, hy⟩⟩

-- The Zombies test fixes one actual profile. On that class it gives exactly
-- the pairwise agreement used by Mary, since the actual world is a member.
open Zombies.Reconstruction in
example {C S F L : Type} (m : Space C X S F L) :
    m.Fixed p ↔ Mary.Reconstruction.FixedByPhysics (fun _ => ()) m.Full p := by
  have here : m.Full m.here := ⟨⟨rfl, m.minimalHere⟩, rfl⟩
  exact ⟨fun h x y hx hy _ => (h x hx).trans (h y hy).symm, fun h x hx => h x _ hx here rfl⟩

-- The same view suffices on one admissible case but fails on the full domain.
example : Mary.Reconstruction.FixedByPhysics (fun _ : Bool => ()) (· = true) (· = true) ∧
    ¬ Descends (fun _ : Bool => ()) (· = true) := by
  refine ⟨fun _ _ hx hy _ => ⟨fun _ => hy, fun _ => hx⟩, ?_⟩
  intro h
  exact Bool.false_ne_true (((descends_iff_constant _ _).mp h false true rfl).mpr rfl)

example : Bat.Reconstruction.Determines view value ↔ Function.FactorsThrough value view :=
  Iff.rfl

-- The Twin Earth theorem supplies the Fission criterion. The Bulgakov critique
-- uses the same proof through its own interface outside the numbered hundred.
example (fallback : B) :
    Fission.Comparison.plan view value ↔ ∀ x y, view x = view y → value x = value y :=
  TwinEarth.Reconstruction.decoder_iff view value fallback

example (fallback : B) :
    (∃ f : A → B, ∀ x, f (view x) = value x) ↔ TwinEarth.Reconstruction.Fixes view value :=
  Bulgakov.recovery_iff view value fallback

-- Check that Mathlib's extension also plugs directly into the old interface.
example (h : Function.FactorsThrough value view) (fallback : B) :
    Fission.Comparison.plan view value :=
  ⟨_, h.extend_apply (fun _ => fallback)⟩

-- Off the image there may be no default. The pointwise test holds vacuously.
example : TwinEarth.Reconstruction.Fixes (fun _ : Empty => ()) (@id Empty) ∧
    ¬ Fission.Comparison.plan (fun _ : Empty => ()) (@id Empty) := by
  constructor
  · intro x
    cases x
  · rintro ⟨f, _⟩
    exact (f ()).elim

example : Becoming.Reconstruction.Congruent view p ↔ Descends view p :=
  (descends_iff_constant view p).symm

-- Free Speech uses a typeclass for the fallback. A decoder exists exactly
-- when the target factors through the observations under that assumption.
open FreeSpeech.Reconstruction in
example [Nonempty B] : Answerable view value ↔ Function.FactorsThrough value view :=
  answer_iff view value

-- Substitutability of a coextensive description in the first position
-- of a strict law amounts to descent along its extension, for each consequent.
open AnomalousMonism.Reconstruction in
example {E D : Type} (m : Model E D) :
    m.ExtensionalLaws ↔ ∀ c, Descends m.fits (fun d => m.Strict d c) := by
  simp only [descends_iff_constant]
  constructor
  · intro h c d e same
    have eq : ∀ x, m.fits d x ↔ m.fits e x := fun x => iff_of_eq (congrFun same x)
    exact ⟨fun hd => h d e c hd eq, fun he => h e d c he (fun x => (eq x).symm)⟩
  · exact fun h d e c hd eq => (h c d e (funext fun x => propext (eq x))).mp hd

-- A genuinely empty observation type requires no fallback, even for values
-- in Empty. Compare the unused Unit observation above.
example : Fission.Comparison.plan (@id Empty) (@id Empty) :=
  (Philosophy.Logic.Observation.recovers_iff_function _ _).mpr
    ⟨Function.FactorsThrough.rfl, ⟨id⟩⟩

-- A total rule must still respect collisions even with a fallback.
example : ¬ Philosophy.Logic.Observation.Recovers (fun _ : Bool => ()) (@id Bool) :=
  fun h => Bool.false_ne_true (h.factorsThrough (a := false) (b := true) rfl)

-- The predicate criterion makes no demands on unobserved inputs.
example : Philosophy.Logic.Observation.Descends (fun _ : Empty => ()) (fun _ => False) :=
  (Philosophy.Logic.Observation.descends_iff _ _).mpr fun x => x.elim

-- The bat study restricts its reports to the image. Even a uniquely
-- determined experience needs an available concept to express it.
open Bat.Reconstruction in
example : Determines (@id Unit) id ∧ ¬ Decodes (@id Unit) id (fun _ : Unit => False) id := by
  refine ⟨fun _ _ => id, fun h => ?_⟩
  obtain ⟨_, impossible, _⟩ := ((decoder_criterion _ _ _ _).mp h).2 ()
  exact impossible

end Reuse.Observation
