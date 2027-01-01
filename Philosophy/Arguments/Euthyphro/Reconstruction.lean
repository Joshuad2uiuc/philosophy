module

public import Std

/-!
# Plato — The Euthyphro dilemma

Can the gods’ reason for loving an act and the grounds for calling it beloved belong to one
kind of explanation?
-/

@[expose] public section
namespace Philosophy.Arguments.Euthyphro

namespace Reconstruction

/- An aspect is a way to characterize an act. The same acts may satisfy
   two aspects without the aspects being interchangeable as reasons. -/
structure Scene (Act God Aspect : Type) where
  holds : Act → Aspect → Prop
  loves : God → Act → Prop
  piety : Aspect
  love : Aspect
  approved : Aspect

abbrev Because (Act Aspect : Type) := Act → Aspect → Aspect → Prop

variable {Act God Aspect : Type}

def Strict (e : Because Act Aspect) : Prop :=
  ∀ x a b, e x a b → ¬e x b a

namespace Scene
variable (s : Scene Act God Aspect)

-- 'love' is the gods' unanimous activity, 'approved' the status of the act.
def Correct : Prop :=
  ∀ x, (s.holds x s.love ↔ ∀ g, s.loves g x) ∧
       (s.holds x s.approved ↔ s.holds x s.love)

def Coextensive : Prop :=
  ∀ x, s.holds x s.piety ↔ s.holds x s.approved

def Factive (e : Because Act Aspect) : Prop :=
  ∀ x a b, e x a b → s.holds x a ∧ s.holds x b

def Motive (e : Because Act Aspect) : Prop :=
  ∀ x, s.holds x s.piety → e x s.piety s.love

def Status (e : Because Act Aspect) : Prop :=
  ∀ x, s.holds x s.love → e x s.love s.approved

def Unified (e : Because Act Aspect) : Prop :=
  s.Factive e ∧ Strict e ∧ s.Motive e ∧ s.Status e

-- Even one direction of the proposed agreement follows from factivity.
theorem unanimous {e : Because Act Aspect} (truth : s.Correct)
    (fact : s.Factive e) (reason : s.Motive e) {x : Act} (hx : s.holds x s.piety) :
    (∀ g, s.loves g x) ∧ s.holds x s.approved := by
  have h := (fact _ _ _ (reason x hx)).2
  exact ⟨(truth x).1.mp h, (truth x).2.mpr h⟩

-- No cross-sense inference. A replacement inside reasons alone already fails.
theorem reason_test {e : Because Act Aspect} (reason : s.Motive e)
    {x : Act} (hx : s.holds x s.piety) (noSelfCitation : ¬e x s.approved s.love) :
    ¬(∀ y a, e y s.piety a ↔ e y s.approved a) ∧ s.piety ≠ s.approved := by
  have h := reason x hx
  refine ⟨fun eq => noSelfCitation ((eq x s.love).mp h), ?_⟩
  intro eq
  rw [eq] at h
  exact noSelfCitation h

theorem two_directions {e : Because Act Aspect} (u : s.Unified e)
    {x : Act} (hx : s.holds x s.piety) :
    (e x s.piety s.love ∧ ¬e x s.love s.piety) ∧
    (e x s.love s.approved ∧ ¬e x s.approved s.love) ∧ s.piety ≠ s.approved := by
  obtain ⟨fact,asym,reason,status⟩ := u
  have p := reason x hx
  have a := status x (fact _ _ _ p).2
  have no := asym _ _ _ a
  exact ⟨⟨p,asym _ _ _ p⟩,⟨a,no⟩,(s.reason_test reason hx no).2⟩

-- Candidate explanation has just the two edges licensed by the activity.
def minimal (x : Act) (a b : Aspect) : Prop :=
  s.holds x s.love ∧
    ((a = s.piety ∧ b = s.love) ∨ (a = s.love ∧ b = s.approved))

-- With agreement on all cases and a pious witness, this completely
-- characterizes which identifications allow the two explanations.
theorem explanation_criterion (truth : s.Correct) (agree : s.Coextensive)
    (witness : ∃ x, s.holds x s.piety) :
    (∃ e, s.Unified e) ↔
      s.piety ≠ s.love ∧ s.love ≠ s.approved ∧ s.piety ≠ s.approved := by
  constructor
  · rintro ⟨e,u⟩
    obtain ⟨x,hx⟩ := witness
    obtain ⟨⟨p,np⟩,⟨a,na⟩,d⟩ := s.two_directions u hx
    exact ⟨by grind,by grind,d⟩
  · rintro ⟨pl,la,pa⟩
    refine ⟨s.minimal,?_,?_,?_,?_⟩
    · intro x a b h
      have love := h.1
      have approved := (truth x).2.mpr love
      have pious := (agree x).mpr approved
      rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨pious,love⟩
      · exact ⟨love,approved⟩
    · unfold Strict minimal
      grind
    · intro x hx
      exact ⟨(truth x).2.mp ((agree x).mp hx), Or.inl ⟨rfl,rfl⟩⟩
    · exact fun _ hx => ⟨hx, Or.inr ⟨rfl,rfl⟩⟩

end Scene

-- Two gods agree about one act and disagree about the other.
def panel (g x : Bool) : Prop := x = true ∨ g = true

def separate : Scene Bool Bool Nat :=
  ⟨fun x _ => x = true, panel, 0, 1, 2⟩

theorem panel_vote (x : Bool) : x = true ↔ ∀ g, panel g x := by
  exact ⟨fun h _ => .inl h,fun h => (h false).resolve_right (by decide)⟩

theorem agreement_model :
    separate.Correct ∧ separate.Coextensive ∧ separate.holds true separate.piety ∧
    separate.loves true false ∧ ¬separate.loves false false ∧
    (∃ e, separate.Unified e) := by
  have truth : separate.Correct := fun x => ⟨panel_vote x,Iff.rfl⟩
  have agree : separate.Coextensive := fun _ => Iff.rfl
  refine ⟨truth,agree,rfl,Or.inr rfl,by simp [separate,panel],?_⟩
  exact (separate.explanation_criterion truth agree ⟨true,rfl⟩).mpr (by decide)

-- An alternative identifies piety with the status of being god-loved.
-- Motives are assessed separately from grounds for applying the label.
def merged : Scene Bool Bool Bool :=
  ⟨fun x _ => x = true, panel, false, true, false⟩

def reason (x a b : Bool) := x = true ∧ a = false ∧ b = true
def application (x a b : Bool) := x = true ∧ a = true ∧ b = false

theorem split_senses :
    merged.Correct ∧ merged.Coextensive ∧ merged.holds true merged.piety ∧
    merged.piety = merged.approved ∧
    (merged.Factive reason ∧ Strict reason ∧ merged.Motive reason) ∧
    (merged.Factive application ∧ Strict application ∧ merged.Status application) ∧
    ¬(∃ e, merged.Unified e) := by
  have truth : merged.Correct := fun x => ⟨panel_vote x,Iff.rfl⟩
  have agree : merged.Coextensive := fun _ => Iff.rfl
  refine ⟨truth,agree,rfl,rfl,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · exact fun _ _ _ h => ⟨h.1,h.1⟩
  · unfold Strict reason
    grind
  · exact fun _ h => ⟨h,rfl,rfl⟩
  · exact fun _ _ _ h => ⟨h.1,h.1⟩
  · unfold Strict application
    grind
  · exact fun _ h => ⟨h,rfl,rfl⟩
  · exact fun h => ((merged.explanation_criterion truth agree ⟨true,rfl⟩).mp h).2.2 rfl

-- The other answer to 10a retains a single asymmetric relation, at the
-- cost of abandoning the premise that the gods respond to prior piety.
theorem conferral :
    merged.holds true merged.piety ∧ merged.piety = merged.approved ∧
    merged.Factive application ∧ Strict application ∧ merged.Status application ∧
    (∀ x, merged.holds x merged.piety → application x merged.love merged.piety) ∧
    ¬merged.Motive application := by
  obtain ⟨_,_,h,e,_,⟨f,a,b⟩,_⟩ := split_senses
  exact ⟨h,e,f,a,b,b,fun m => a _ _ _ (b true h) (m true h)⟩

end Reconstruction

end Philosophy.Arguments.Euthyphro
end
