module

import Philosophy.Critiques.Ontological.Hume

namespace Tests.HumeCritique

open Philosophy.Critiques.Ontological.Hume
open Philosophy.Arguments.DivineExistence
open Philosophy.Arguments.Ontological

open Anselm in
example :
    let r := exampleReading false true
    Realized r true ∧ CanDeny r true ∧
      ¬ Match r.imagines (fun i s => r.depicts s i true)
        (fun _ : Unit => True) (fun i _ => r.actual i true) := by
  obtain ⟨_, _, picture, rank, _, _, top, _, denial⟩ := countermodel_without_absence_rank
  obtain ⟨existsHere, _⟩ := denial_anselm _ top picture rank denial
  refine ⟨existsHere, denial, fun sound => ?_⟩
  obtain ⟨_, _, empty⟩ := transfer_gap sound denial
  exact empty existsHere

example : ¬ Anselm.CanDeny rotating true := separate_anselm.2.2.2.2.2

open Fifth in
example : ¬ realization divided := by
  obtain ⟨meaning, all, perfect, clear, stable, _, _, absent, _⟩ := countermodel_without_realization
  exact denial_descartes _ meaning all perfect clear stable ⟨divided.actual, trivial, absent⟩

open Fifth in
example : ¬ Separate (fun _ => True) (exemplifies inhabited) := by
  obtain ⟨meaning, all, perfect, clear, bridge, stable, _⟩ := joint_model
  exact (separate_descartes _ meaning all perfect clear bridge).2 stable

-- Remove the claim that necessary existence is a perfection. Now even
-- occupancy at every situation permits a different individual each time.
def rotatingIdea : Fifth.Model Bool Bool Unit where
  actual := false
  existsAt x w := x = w
  holds _ _ _ := False
  perfection _ := False
  included _ := False
  necessaryExistence := ()
  clear := True

open Fifth in
example : semantics rotatingIdea ∧ supreme rotatingIdea ∧ rotatingIdea.clear ∧
    realization rotatingIdea ∧ essential rotatingIdea ∧ ¬ existencePerfect rotatingIdea ∧
    necessaryInstance rotatingIdea ∧ Separate (fun _ => True) (exemplifies rotatingIdea) := by
  simp [semantics, supreme, realization, essential, existencePerfect, necessaryInstance,
    Separate, exemplifies, rotatingIdea, Bool.forall_bool, Bool.exists_bool]

-- Loss of qualification is consistent with continued existence.
open Fifth in
example : ¬ Separate (fun _ => True) changing.existsAt ∧
    Separate (fun _ => True) (exemplifies changing) := by
  obtain ⟨meaning, all, perfect, clear, bridge, _, _, absent, _⟩ := countermodel_without_essence
  exact ⟨(separate_descartes _ meaning all perfect clear bridge).1,
    separate_of_gap ⟨changing.actual, trivial, absent⟩⟩

open Leibniz in
example : actual populated ∧ ¬ actual (exampleFrame false) :=
  ⟨denial_leibniz.2.1, countermodel_without_existence_bridge.2.2.2.2.2.2⟩

open Leibniz Leibniz.Quality in
example : ¬ compatible overlap (fun q => q = wisdom ∨ q = ignorance) := by
  rintro ⟨_, _, _, all⟩
  exact all wisdom (.inl rfl) (all ignorance (.inr rfl))

open Leibniz in
example : ¬ (∀ x y, bears overlap (perfection overlap) overlap.here x →
    bears overlap (perfection overlap) overlap.here y → x = y) := by
  intro unique
  obtain ⟨rules, _, occupied, each⟩ := separate_leibniz
  obtain ⟨x, fixed⟩ := fixed_of_unique overlap rules occupied unique
  obtain ⟨w, _, gone⟩ := each x
  exact gone (fixed w)

-- From the true world, the two alternatives in the model below match
-- a picture with a sole bearer at true and no bearer at false.
open ScottKB ScottKB.Tests in
example : Gap (allR true) (G anchor) := by
  have sound : Match (fun _ => True) (fun (_ : Unit) (s : Bool) => s = true)
      (allR true) (G anchor) := by
    intro s _
    refine ⟨s, trivial, ?_⟩
    cases s with
    | false => exact iff_of_false (by simp) no_witness_at_false
    | true => exact iff_of_true ⟨(), rfl⟩ ⟨(), fun _ h => h⟩
  exact transfer_gap sound ⟨false, trivial, by simp⟩

-- All other Scott axioms hold. The present world has a witness.
open ScottKB ScottKB.Tests in
example : ex (G anchor) true ∧ ¬ A5 allR anchor := by
  obtain ⟨a, _, b, c, _, _, sym, _⟩ := omit_a5
  exact ⟨⟨(), fun _ h => h⟩, denial_scott (w := true) a b c sym
    ⟨false, trivial, no_witness_at_false⟩⟩

open ScottKB in
example :
    let p := pointed (fun b : Bool => b)
    Separate (fun _ => True) (G p) ∧ ¬ Separate (Eq false) (G p) := by
  obtain ⟨sc, sym, _⟩ := two_world_model
  have checked := separate_scott sc sym false
  exact ⟨checked.2.2.2.2, checked.1⟩

end Tests.HumeCritique
