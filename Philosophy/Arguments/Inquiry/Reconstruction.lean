module

public import Std

/-!
# Plato — Meno’s paradox of inquiry

Must a learner already know the answer to recognize it when it turns up?
-/

@[expose] public section
namespace Philosophy.Arguments.Inquiry

namespace Reconstruction

/-- The learner knows the task. Alternatives encode unresolved answers and
the replies the learner can obtain from particular checks. -/
structure Problem (W A Q : Type) where
  possible : W → Prop
  answer : W → A
  reply : W → Q → Bool

inductive Plan (Q A : Type) where
  | give (answer : A)
  | ask (question : Q) (yes no : Plan Q A)

variable {W A Q B C : Type}

def run (read : Q → Bool) : Plan Q B → B
  | .give b => b
  | .ask q yes no => if read q then run read yes else run read no

def follow (plan : Plan Q B) (next : B → Plan Q C) : Plan Q C :=
  match plan with
  | .give b => next b
  | .ask q yes no => .ask q (follow yes next) (follow no next)

theorem follow_read (read : Q → Bool) (plan : Plan Q B) (next : B → Plan Q C) :
    run read (follow plan next) = run read (next (run read plan)) := by
  induction plan with
  | give => rfl
  | ask q yes no ih jh =>
    cases h : read q <;> simp [follow, run, h, ih, jh]

def outputs : Plan Q B → List B
  | .give b => [b]
  | .ask _ yes no => outputs yes ++ outputs no

theorem output_mem (read : Q → Bool) (plan : Plan Q B) :
    run read plan ∈ outputs plan := by
  induction plan with
  | give => exact List.mem_cons_self
  | ask q yes no ih jh =>
    cases h : read q <;> simp [run, outputs, h, ih, jh]

variable (p : Problem W A Q)

def Already := ∃ a, ∀ w, p.possible w → a = p.answer w

def Solves (plan : Plan Q A) := ∀ w, p.possible w → run (p.reply w) plan = p.answer w

def Find := ∃ plan, Solves p plan

def Inquiry := ¬ Already p ∧ Find p

def Recognize (a : A) :=
  ∃ test : Plan Q Bool, ∀ w, p.possible w → (run (p.reply w) test = true ↔ a = p.answer w)

/-- A description may be the same question at each alternative while its
extension still depends on the unresolved calculations. -/
def Specifies (d : W → A → Prop) :=
  ∀ w, p.possible w → ∀ a, d w a ↔ a = p.answer w

def FixedExtension (d : W → A → Prop) :=
  ∀ u v, p.possible u → p.possible v → ∀ a, d u a ↔ d v a

theorem fixed_target (w : W) (hw : p.possible w) :
    (∃ d, Specifies p d ∧ FixedExtension p d) ↔ Already p := by
  constructor
  · rintro ⟨d, hd, same⟩
    refine ⟨p.answer w, fun v hv => (hd v hv _).mp ?_⟩
    exact (same w v hw hv _).mp ((hd w hw _).mpr rfl)
  · rintro ⟨a, ha⟩
    refine ⟨fun _ b => b = a, fun v hv b => ?_, fun _ _ _ _ _ => Iff.rfl⟩
    rw [ha v hv]

def Blind := ∀ u v, p.possible u → p.possible v → ∀ q, p.reply u q = p.reply v q

/-- A local version suffices to block finding. -/
theorem obstruction (u v : W) (hu : p.possible u) (hv : p.possible v)
    (same : ∀ q, p.reply u q = p.reply v q) (different : p.answer u ≠ p.answer v) :
    ¬ Find p := by
  rintro ⟨t, ht⟩
  apply different
  rw [← ht u hu, ← ht v hv, funext same]

theorem uninformative (w : W) (hw : p.possible w) (blind : Blind p) :
    Find p ↔ Already p := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨run (p.reply w) t, fun v hv => ?_⟩
    rw [funext (blind w v hw hv)]
    exact ht v hv
  · rintro ⟨a, ha⟩
    exact ⟨.give a, ha⟩

theorem dilemma (w : W) (hw : p.possible w) (blind : Blind p) : ¬ Inquiry p :=
  fun h => h.1 ((uninformative p w hw blind).mp h.2)

theorem recognize_of_find [DecidableEq A] (f : Find p) (a : A) : Recognize p a := by
  obtain ⟨t, ht⟩ := f
  refine ⟨follow t (fun b => .give (decide (a = b))), fun w hw => ?_⟩
  simp [follow_read, ht w hw, run]

/-- Compile recognition procedures to a search on a given menu.
The result has a guarantee only for worlds covered by that menu. -/
theorem compile (tests : ∀ a, Recognize p a) (defaultAnswer : A) (menu : List A) :
    ∃ t : Plan Q A, ∀ w, p.possible w → p.answer w ∈ menu →
        run (p.reply w) t = p.answer w := by
  induction menu with
  | nil =>
    exact ⟨.give defaultAnswer, fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons a rest ih =>
    obtain ⟨check, hc⟩ := tests a
    obtain ⟨tail, ht⟩ := ih
    refine ⟨follow check (fun b => if b then .give a else tail), fun w hw hm => ?_⟩
    rw [follow_read]
    by_cases h : a = p.answer w
    · simp [(hc w hw).mpr h, run, h]
    · have miss := mt (hc w hw).mp h
      have mem := (List.mem_cons.mp hm).resolve_left (Ne.symm h)
      simp [miss, ht w hw mem]

theorem criterion [DecidableEq A] (w : W) :
    Find p ↔ (∃ menu : List A, ∀ v, p.possible v → p.answer v ∈ menu) ∧
      ∀ a, Recognize p a := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨outputs t, fun v hv => ?_⟩, recognize_of_find p ⟨t, ht⟩⟩
    rw [← ht v hv]
    exact output_mem _ _
  · rintro ⟨⟨menu, covers⟩, tests⟩
    obtain ⟨t, ht⟩ := compile p tests (p.answer w) menu
    exact ⟨t, fun v hv => ht v hv (covers v hv)⟩

/-- Even universal recognizability need not give a uniform finite search. -/
def number : Problem Nat Nat Nat := ⟨fun _ => True, id, fun w a => decide (a = w)⟩

theorem above (xs : List Nat) : ∃ n, ∀ x ∈ xs, x < n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, h⟩ := ih
    refine ⟨max (x+1) n, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h'
    · omega
    · have := h y h'
      omega

theorem unbounded_search : (∀ a, Recognize number a) ∧ ¬ Find number := by
  constructor
  · intro a
    refine ⟨.ask a (.give true) (.give false), fun w _ => ?_⟩
    simp [run, number]
  · intro f
    obtain ⟨xs, h⟩ := ((criterion number 0).mp f).1
    obtain ⟨n, hn⟩ := above xs
    exact Nat.lt_irrefl n (hn n (h n True.intro))

namespace Square

inductive Side where | four | three | diagonal
  deriving DecidableEq
open Side

/-- A tentative area report splits each candidate figure into two groups.
The true report combines the four half-squares in two pairs. -/
def report : Side → Side → Nat × Nat
  | diagonal, four => (8,8)
  | diagonal, three => (3,6)
  | diagonal, diagonal => (2+2,2+2)
  | four, four => (4,4)
  | four, three => (3,6)
  | four, diagonal => (2,2)
  | three, four => (8,8)
  | three, three => (3,5)
  | three, diagonal => (2,2)

def area (w a : Side) := (report w a).1 + (report w a).2

theorem specification (w a : Side) : area w a = 2 * (2 * 2) ↔ a = w := by
  cases w <;> cases a <;> decide

/-- A question checks only one subtotal. -/
def square : Problem Side Side (Side × Nat) :=
  ⟨fun _ => True, id, fun w q => decide ((report w q.1).2 = q.2)⟩

def plan : Plan (Side × Nat) Side :=
  .ask (four, 4) (.give four) (.ask (three, 5) (.give three) (.give diagonal))

theorem square_inquiry : Inquiry square ∧ Solves square plan ∧
    ∀ a, Recognize square a := by
  have solves : Solves square plan := by
    intro w _
    cases w <;> rfl
  refine ⟨⟨?_, plan, solves⟩, solves, recognize_of_find square ⟨plan,solves⟩⟩
  rintro ⟨a, ha⟩
  have bad : four = three := (ha four True.intro).symm.trans (ha three True.intro)
  contradiction

def doubleArea (w a : Side) := area w a = 2 * (2 * 2)

theorem described_target : Specifies square doubleArea ∧ ¬ FixedExtension square doubleArea := by
  have spec : Specifies square doubleArea := fun w _ a => specification w a
  exact ⟨spec, fun rigid => square_inquiry.1.1
    ((fixed_target square diagonal True.intro).mp ⟨_, spec, rigid⟩)⟩

theorem one_question_fails (q : Side × Nat) (yes no : Side) :
    ¬ Solves square (.ask q (.give yes) (.give no)) := by
  intro h
  have two (w : Side) : yes = w ∨ no = w := by
    have hw := h w True.intro
    simp only [run] at hw
    split at hw
    · exact Or.inl hw
    · exact Or.inr hw
  have hf := two four
  have ht := two three
  have hd := two diagonal
  cases yes <;> cases no <;> simp_all

end Square
end Reconstruction

end Philosophy.Arguments.Inquiry
end
