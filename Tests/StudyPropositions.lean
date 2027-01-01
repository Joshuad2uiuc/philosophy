module

import Philosophy.Logic.Studies.Propositions

namespace Tests.StudyPropositions

open Philosophy.Logic.Bilateral Philosophy.Logic.Studies.Propositions
open Formula Letter

example : ¬Entails Bivalent
    (fun a => a = conj (atom all_mortal) (atom socrates_human)) (atom socrates_mortal) :=
  fun h => socrates.2.1 (classical_iff_boolean.mp h)

-- Adding the bridge leaves the premises jointly satisfiable.
example :
    let premise := conj (atom all_mortal) (atom socrates_human)
    let rule := material (atom all_mortal) (material (atom socrates_human) (atom socrates_mortal))
    ∃ b, boolean b premise = true ∧ boolean b rule = true :=
  ⟨fun _ => true, rfl, rfl⟩

-- A material conditional true on one row need not be a tautology.
example : ¬BooleanEntails (fun _ => False) (material (atom false) (atom true)) := by
  intro h
  apply one_row.2
  intro b hb
  apply material_deduction.mp h b
  rintro a (ha | hfalse)
  · exact hb a ha
  · contradiction

-- An alarm requires both inputs. The all-clear condition uses only NAND after compilation.
example (b : Bool → Bool) :
    run b (compile (neg (conj (atom true) (atom false)))) = !(b true && b false) :=
  compile_correct b _

example : (turn (turn (true, false))).1 = false :=
  congrArg Prod.fst (demi_negation.2.1 (true, false))

-- Conditional subtraction on a dry weekend cannot recover Saturday's report.
example : (!false || (false && false)) = true := rain_subtraction.2.2.1

-- Sunday is none, Saturday is some (). Saturday's report is independent.
example (b : Unit → Bool) :
    forget (conj (atom (some ())) (atom none)) b = b () :=
  (recover_report (atom (some ()))).mpr (fun _ => rfl) b false

-- Using Sunday itself as the other conjunct breaks recovery.
example : ¬∀ (b : Unit → Bool) x,
    forget (conj (atom none) (atom none)) b = boolean (vary b x) (atom none) :=
  fun h => Bool.noConfusion ((recover_report (atom none)).mp h (fun _ => true))

end Tests.StudyPropositions
