module

public import Philosophy.Arguments.Ontological.ModalLanguage

@[expose] public section
namespace Philosophy.Arguments.Ontological

namespace Valuations
open ScottKB ScottKB.Admissible ScottKB.Varying PropertyRanges ModalLanguage

-- Any family of propositional valuations can be represented by existential
-- claims about the second individual. The same range works for all families.
variable {W V : Type} {R : Access W}
def encode (v : V → W → Prop) (i : V) : Property W Bool :=
  fun x w => x = false ∧ v i w

def ordinary (r : Access W) (v : V → W → Prop) : Form V → Sentence W
  | .someOf a => v a
  | .negation p => fun w => ¬ ordinary r v p w
  | .both p q => fun w => ordinary r v p w ∧ ordinary r v q w
  | .must p => box r (ordinary r v p)

theorem faithful (r : Access W) (v : V → W → Prop) (p : Form V) :
    meaning r everywhere (encode v) p = ordinary r v p := by
  induction p with
  | someOf a =>
    funext w
    apply propext
    exact ⟨fun ⟨_,_,_,h⟩ => h,fun h => ⟨false,True.intro,rfl,h⟩⟩
  | negation p ih => simp only [meaning,ordinary,ih]
  | both p q ip iq => simp only [meaning,ordinary,ip,iq]
  | must p ih => simp only [meaning,ordinary,ih]

theorem free_fragment (sr : Serial R) (v : V → W → Prop) :
    ∃ (d : Domain W Bool) (pos : Positive W Bool),
      Postulates d everywhere R pos ∧
      (∀ x w, god d pos x w ↔ x = true) ∧
      (∀ i, d (encode v i)) ∧
      (∀ p, meaning R everywhere (encode v) p = ordinary R v p) := by
  refine ⟨_,_,along_model (fun _ => true) sr,distinguished true R,?_,faithful R v⟩
  intro i w z _
  simp [encode]

-- In contrast, requiring parameter closure forces collapse in that same
-- grammar for every admitted vocabulary (fixed population).
theorem closed_fragment {I : Type} {d : Domain W I} {pos : Positive W I}
    (sc : Postulates d everywhere R pos) (sym : B R) (closed : ParamClosed d)
    (v : V → Property W I) (allowedV : ∀ i, d (v i)) :
    Collapses R everywhere v := by
  apply (atom_criterion sym v).mpr
  intro i w z edge
  have stable := param_forces sc sym closed _ (allowedV i)
  exact ⟨fun ⟨x,h,p⟩ => ⟨x,h,(stable x w z edge).mp p⟩,
    fun ⟨x,h,p⟩ => ⟨x,h,(stable x w z edge).mpr p⟩⟩
end Valuations

end Philosophy.Arguments.Ontological
