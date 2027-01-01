module

import Philosophy.Critiques.Bulgakov.Fichte
import Philosophy.Critiques.Bulgakov.Hegel
import Philosophy.Critiques.Bulgakov.Spinoza

namespace BulgakovTests

open Philosophy.Critiques.Bulgakov

example : Recovers (Judgment.linked .copula) (Judgment.linked .predicate) :=
  Judgment.mutual_with_recovery.2.2 _ _

example : ¬ Recovers (Judgment.free .copula) (Judgment.free .predicate) :=
  Judgment.mutual_without_recovery.2 _ _ (by decide)

example : ¬ Recovers Fichte.Position.self Fichte.opposite ∧
    ¬ Recovers Fichte.Position.opposes Fichte.opposite :=
  ⟨Fichte.self_alone, Fichte.opposition_rule.2.2.1⟩

example : Recovers (fun e : Fichte.Sample => Fichte.observed e.val) (fun e => e.val.kind) ∧
    ¬ Recovers Fichte.observed Fichte.Encounter.kind :=
  Fichte.check_and_content.2

example : Recovers (fun t : Fichte.Tactile => Fichte.feel t.val) (fun t => t.val.kind) ∧
    ¬ Recovers Fichte.feel Fichte.Touch.kind :=
  Fichte.felt_resistance.2.2.2

example : Hegel.speaker ⟨true, true, false⟩ = false ∧
    Hegel.speaker ⟨true, false, false⟩ = true ∧ ¬ Recovers Hegel.report Hegel.speaker :=
  ⟨rfl, rfl, Hegel.shared_predicates.1⟩

example : Recovers (fun u : Hegel.Utterance => (u.opener, u.reply)) Hegel.speaker :=
  Hegel.situated_speech.1

example : ∀ x y : Bool, (true, !x) = (true, !y) → x = y :=
  (Hegel.individuation (fun x => (true, !x))).mp Hegel.richer_profile.2

example (admit : Hegel.Report → Prop) (h : Recovers Hegel.Report.basis admit) :
    admit (Hegel.treeReport false) ↔ admit (Hegel.houseReport false .sight) :=
  (Hegel.rival_reports false).2.2 admit h

example : Recovers (fun u : Hegel.Scripted => (u.val.opener, u.val.tree))
    (fun u => Hegel.speaker u.val) :=
  Hegel.fixed_order.1

example : ∃ admit : Hegel.Report → Prop, Recovers Hegel.Report.basis admit ∧
    admit (Hegel.treeReport true) ∧ ¬ admit (Hegel.houseReport true .hearsay) := by
  obtain ⟨policy, h, tree, _, reply⟩ := Hegel.changed_evidence true
  exact ⟨policy, h, tree, reply⟩

open Spinoza

example : ¬ Recovers (occupied (reading false)) (reading false).owner :=
  (bare_being _ participation.1).2.1

example (m : Model) (h : Claims m) (impersonal : ¬ m.personal .divine)
    (weak : PersonalExpression m) : ¬ Upward m :=
  fun up => personal_bridge.1 m h impersonal (transfer m weak up)

example (m : Model) (h : Claims m) :
    (Upward m ↔ PersonalLover m) ∧ (Upward m ↔ m.personal .divine) :=
  ⟨(personality_equivalences m h).2.2, (personality_equivalences m h).1⟩

example : throughMind .expression .divine .finite ∧
    ¬ (reading false).personal .divine ∧ ¬ PersonalLover (reading false) :=
  ⟨qualified_attribution.2.2.2.1, qualified_attribution.2.2.2.2.2.2⟩

example : ∃ m : Model, ¬ m.personal .divine ∧ PersonalLover m ∧ m.intellectual .expression := by
  let m := { reading false with intellectual := fun a => a = Act.expression }
  have h := finite_love_only.2.2.2.2.2
  exact ⟨m, h.2.2.1, h.2.2.2, h.1⟩

end BulgakovTests
