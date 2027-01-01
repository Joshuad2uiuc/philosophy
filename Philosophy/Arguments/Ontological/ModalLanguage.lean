module

public import Philosophy.Arguments.Ontological.PropertyRanges

@[expose] public section
namespace Philosophy.Arguments.Ontological

namespace ModalLanguage
open ScottKB ScottKB.Varying ScottKB.Admissible

-- No names for worlds. Atomic sentences say that some existing individual
-- exemplifies a predicate from a specified vocabulary.
inductive Form (V : Type) where
  | someOf (a : V)
  | negation (p : Form V)
  | both (p q : Form V)
  | must (p : Form V)

variable {W I V : Type} {D : Domain W I} {E : Property W I}
  {R : Access W} {P : Positive W I}

def meaning (r : Access W) (e : Property W I) (v : V → Property W I) :
    Form V → Sentence W
  | .someOf a => exAt e (v a)
  | .negation p => fun w => ¬ meaning r e v p w
  | .both p q => fun w => meaning r e v p w ∧ meaning r e v q w
  | .must p => box r (meaning r e v p)

def Stable (r : Access W) (f : Sentence W) : Prop := ∀ w z, r w z → (f w ↔ f z)
def Collapses (r : Access W) (e : Property W I) (v : V → Property W I) : Prop :=
  ∀ p w, meaning r e v p w → box r (meaning r e v p) w

-- On symmetric frames, a contingent formula exists in this grammar iff
-- some existential atom distinguishes adjacent worlds. No Scott axioms here.
theorem atom_criterion (sym : B R) (v : V → Property W I) :
    Collapses R E v ↔ ∀ a, Stable R (exAt E (v a)) := by
  constructor
  · intro h a w z wz
    exact ⟨fun hw => h (.someOf a) w hw z wz, fun hz => h (.someOf a) z hz w (sym w z wz)⟩
  · intro atoms p
    have stable : Stable R (meaning R E v p) := by
      induction p with
      | someOf a => exact atoms a
      | negation p ih => exact fun w z r => not_congr (ih w z r)
      | both p q ip iq => exact fun w z r => and_congr (ip w z r) (iq w z r)
      | must p ih =>
        intro w z wz
        constructor
        · intro h u zu
          exact (ih z u zu).mp (h z wz)
        · intro h u wu
          exact (ih w u wu).mp (h w (sym w z wz))
    exact fun w h z wz => (stable w z wz).mp h

-- Even a property that mentions its individual variable can carry a sentence.
-- It suffices that its extension agrees with the sentence on Godlike bearers.
theorem local_carrier (sc : Postulates D E R P) (sym : B R)
    (f : Sentence W) (q : Property W I) (ok : D q)
    (tracks : ∀ x w, E x w → god D P x w → (q x w ↔ f w)) :
    Stable R f := by
  have fw : ∀ w z, R w z → f w → f z := by
    intro w z wz h
    obtain ⟨x,hx,gx⟩ := necessary sc sym z w (sym w z wz)
    obtain ⟨y,hy,gy⟩ := necessary sc sym w z wz
    exact (tracks y z hy gy).mp
      ((essential sc gx).2 q ok ((tracks x w hx gx).mpr h) z wz y hy gy)
  exact fun w z wz => ⟨fw w z wz, fw z w (sym w z wz)⟩

-- Test a proposed repair banning abstractions with an unused variable.
-- If G(x) ∧ ∃y.Q(y) remains available for every atom, contingency
-- is still lost even for nested modal compounds in the specified language.
theorem guarded_atoms (sc : Postulates D E R P) (sym : B R)
    (v : V → Property W I)
    (allow : ∀ a, D (fun x w => god D P x w ∧ exAt E (v a) w)) :
    Collapses R E v := by
  apply (atom_criterion sym v).mpr
  intro a
  exact local_carrier sc sym _ _ (allow a)
    (fun _ _ _ g => ⟨And.right, fun h => ⟨g,h⟩⟩)

end ModalLanguage

namespace ModalLanguage
open ScottKB ScottKB.Admissible ScottKB.Varying PropertyRanges

theorem live_exception :
    D Q ∧ Postulates D everywhere Tests.allR (pointed A) ∧
    ¬ Collapses Tests.allR everywhere (fun _ : Unit => Q) := by
  refine ⟨allowed, restricted, ?_⟩
  intro h
  obtain ⟨x,hx⟩ := changes.1
  obtain ⟨y,_,hy⟩ := h (.someOf ()) true ⟨x,True.intro,hx⟩ false True.intro
  exact changes.2 ⟨y,hy⟩

-- The guarded lift is missing even though its free individual really matters:
-- at the true world it holds of true but not of false.
def guardedQ : Property Bool Bool :=
  fun x w => god D (pointed A) x w ∧ exAt everywhere Q w

theorem genuine_dependence :
    guardedQ true true ∧ ¬ guardedQ false true ∧ ¬ D guardedQ := by
  obtain ⟨x,hx⟩ := changes.1
  refine ⟨⟨fun _ _ h => h, x,True.intro,hx⟩,?_,?_⟩
  · intro h
    exact Bool.false_ne_true ((distinguished true Tests.allR false true).mp h.1)
  · intro ok
    exact live_exception.2.2 (guarded_atoms restricted (fun _ _ _ => True.intro)
      (fun _ : Unit => Q) (fun _ => ok))
end ModalLanguage

end Philosophy.Arguments.Ontological
