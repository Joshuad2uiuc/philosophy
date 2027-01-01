module

import Philosophy.Critiques.Ontological.Gaunilo

namespace Tests.GauniloCritique

open Philosophy.Critiques.Ontological.Gaunilo
open Philosophy.Arguments.DivineExistence Philosophy.Arguments.Ontological

open Anselm in
example : ∃ c, Maximal (exampleReading false false) c ∧ Realized (exampleReading false false) c := by
  obtain ⟨heard, grasp, picture, rank, _⟩ := joint_model
  exact (hearing_anselm _ heard picture rank).1.mp grasp

example : ¬ Anselm.Realized Lands.coast 1 := island_anselm.2.2.2.2.2.2.2.1

open Anselm Lands in
example :
    let m := comparison true
    Realized m 1 ∧ ¬Realized m 0 ∧
      (∃ d, land d ∧ m.counterpart d 0 ∧ m.greater d 0) := by
  intro m
  obtain ⟨_, picture, rank, top, _, _, _, rule, _, _, absent, _⟩ := island_boundary true
  have keep := rule.mpr rfl
  have seen : m.conceivable 0 := Nat.zero_le _
  obtain ⟨d, k, vis, same, pictured⟩ :=
    stays_of_preserves m land picture keep (Nat.zero_le _) seen absent
  exact ⟨parity_of_preserves m land picture rank keep top, absent,
    d, k, same, rank 0 d seen absent vis same pictured⟩

open Lands in
example :
    let m := comparison false
    Stays m land 1 ∧ ¬ Preserves m land ∧ ¬ Stays m land 0 := by
  intro m
  obtain ⟨_, _, _, _, localRule, existsHere, _, rule, _, _, _, low⟩ := island_boundary false
  exact ⟨localRule.mpr existsHere, fun h => Bool.false_ne_true (rule.mp h),
    fun h => Bool.false_ne_true (low.mp h)⟩

open Fifth in
example : actualInstance inhabited := by
  obtain ⟨sem, all, ep, clear, bridge, stable, _⟩ := joint_model
  exact (hearing_descartes _ sem all ep clear stable).1.mp bridge

example : ¬ Fifth.realization strengthened := island_descartes.2.2.2.2.2.2.1

open Leibniz in
example : actual (exampleFrame true) := (hearing_leibniz _ joint_model.1).1.2

open Leibniz in
example : ¬ ∃ x, bears (Shore.world false) (fun _ => True) false x :=
  fun h => Bool.false_ne_true ((island_leibniz false).2.2.2.2.mp h)

open ScottKB in
example : valid (box Eq (ex (G (pointed (fun _ : Unit => ()))))) :=
  (hearing_scott singleton_model.1 singleton_model.2).1.2

open ScottKB in
example :
    let pos := pointed (fun _ : Unit => false)
    let land : Property Unit Bool := fun x _ => x = true
    ex land () ∧ ¬ pos (fun x v => G pos x v ∧ land x v) () := by
  intro pos land
  obtain ⟨sc, sym⟩ := pointed_model (fun _ : Unit => false)
  exact ⟨⟨true, rfl⟩, fun h => Bool.false_ne_true ((island_scott sc sym land ()).1.mp h)⟩

end Tests.GauniloCritique
