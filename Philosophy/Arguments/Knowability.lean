module

public import Philosophy.Arguments.Knowability.Readings
public import Philosophy.Arguments.Knowability.Comparison

/-!
# Fitch — The knowability paradox

Preserve the conflict inside a single evaluation. Separate the content admitting a state from
the report evaluated there after an update.
-/

@[expose] public section
namespace Philosophy.Arguments.Knowability

namespace Revision
open Comparison

open Reconstruction
variable {W : Type}

def Whether (k : Operator W) (p : Assertion W) (x : W) :=
  k (report k p) x ∨ k (deny (report k p)) x

def BothRules (k : Operator W) (p : Assertion W) (x : W) :=
  Local k p x ∧ Here k p x ∧ RightTrue k p ∧ Apart k p Eq x ∧ Merge k p Eq Eq x

theorem candidate (k : Operator W) (p : Assertion W) (x : W)
    (h : BothRules k p x) : ¬ k (report k p) x :=
  first k p h.1 h.2.1

theorem combined (k : Operator W) (p : Assertion W) (x : W)
    (h : BothRules k p x) : ¬ k (report k p) x :=
  pooled k p h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem rules (e : Relation W) (p : Assertion W) (x : W)
    (refl : ∀ y, e y y) : BothRules (box e) p x := by
  refine ⟨fun a => a x (refl x), fun a y h => (a y h).1,
    fun z hz => hz z (refl z), fun a =>
    ⟨⟨x,rfl,fun y hy => (a y hy).1⟩,⟨x,rfl,fun y hy => (a y hy).2⟩⟩, ?_⟩
  rintro _ _ rfl rfl _ _
  exact ⟨x,rfl,rfl,id,id⟩

abbrev light : Assertion Bool := fun y => y = true
abbrev allOn : Relation Bool := fun _ _ => True
abbrev before := report (box allOn) light
abbrev after := Time.cut allOn before
theorem ok : before true ∧ ¬ before false :=
  ⟨⟨rfl,fun h => Bool.noConfusion (h false trivial)⟩,fun h => Bool.noConfusion h.1⟩

theorem original_answers : BothRules (box after) light true ∧
    ¬ box after (report (box after) light) true := by
  have h := rules after light true (fun _ => ⟨trivial,Iff.rfl⟩)
  exact ⟨h, candidate _ _ _ h⟩

theorem cut_truth (e : Relation W) (p : Assertion W) (x : W)
    (f : e x x) (a : report (box e) p x) :
    let j := Time.cut e (report (box e) p)
    box j (report (box e) p) x ∧ box j (deny (report (box j) p)) x ∧
    ¬ box j (report (box j) p) x := by
  have h := Time.changed_content e p x f a
  exact ⟨h.1,fun _ hy r => r.2 (fun _ hz => (hz.2.mp (hy.2.mp a)).1),h.2.2⟩

theorem updated : Whether (box after) light true ∧
    ¬ box after (report (box after) light) true :=
  let h := cut_truth allOn light true trivial ok.1
  ⟨Or.inr h.2.1,h.2.2⟩

theorem gate (a : Assertion Bool) (yes : a true) :
    Whether (box (Time.cut allOn a)) light true ↔ ¬ a false := by
  let j := Time.cut allOn a
  constructor
  · rintro (h|h) no
    · exact combined _ _ _ (rules j light true (fun _ => ⟨trivial,Iff.rfl⟩)) h
    · exact h true ⟨trivial,Iff.rfl⟩
        ⟨rfl,fun hp => Bool.noConfusion (hp false ⟨trivial,⟨fun _ => no,fun _ => yes⟩⟩)⟩
  · intro none
    right
    intro y hy h
    exact h.2 (by
      intro z hz
      cases z
      · exact False.elim (none (hz.2.mp (hy.2.mp yes)))
      · rfl)

abbrev weak := Time.cut allOn (fun _ => True)
theorem weaker : BothRules (box weak) light true ∧ ¬ Whether (box weak) light true :=
  ⟨rules weak light true (fun _ => ⟨trivial,Iff.rfl⟩),
    fun h => (gate (fun _ => True) trivial).mp h trivial⟩

-- A deliberately limited observer registers only contents excluding darkness.
def registers : Operator Bool := fun a y => box after a y ∧ ¬ a false
theorem same_cut : registers before true ∧ registers light true ∧
    BothRules registers light true ∧ ¬ Whether registers light true := by
  have b := (cut_truth allOn light true trivial ok.1).1
  have k : registers light true :=
    ⟨fun y hy => (b y hy).1, fun h => Bool.noConfusion h⟩
  have no : ¬ registers (report registers light) true :=
    fun h => (h.1 true ⟨trivial,Iff.rfl⟩).2 k
  refine ⟨⟨b,ok.2⟩,k,⟨fun h => h.1 _ ⟨trivial,Iff.rfl⟩,fun _ => k,
    fun _ h => h.1 _ ⟨trivial,Iff.rfl⟩,fun h => (no h).elim,?_⟩,?_⟩
  · rintro _ _ rfl rfl _ _
    exact ⟨true,rfl,rfl,id,id⟩
  · rintro (h|h)
    · exact no h
    · exact h.2 (fun r => Bool.noConfusion r.1)

theorem static (k : Operator W) (p : Assertion W) (d e r : Relation W) (x : W)
    (old : report k p x)
    (h : (∀ y, d x y → Local k p y ∧ Here k p y) ∨
      (RightTrue k p ∧ ∀ y, d x y → Apart k p e y ∧ Merge k p e r y)) :
    Unknowable d k x ∧ ¬ dia d (k (report k p)) x := by
  apply transfer k p old.1 old.2
  intro y dy
  rcases h with l | ⟨t,m⟩
  · exact first _ _ (l y dy).1 (l y dy).2
  · exact pooled _ _ t (m y dy).1 (m y dy).2

end Revision

end Philosophy.Arguments.Knowability
end
