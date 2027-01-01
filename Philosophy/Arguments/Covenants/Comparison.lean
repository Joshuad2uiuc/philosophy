module

public import Philosophy.Arguments.Covenants.Reconstruction

/-!
# Hobbes — Covenants and the sword

When do the stated grounds defeat or preserve a demand to keep this exchange?
-/

@[expose] public section
namespace Philosophy.Arguments.Covenants

namespace Comparison

open Reconstruction
inductive Reading | words | trust | received
open Reading
structure Situation where
  authorized : Bool
  support : Nat
  threat : Nat
def penalty (s : Situation) := if s.authorized then s.support else 0
def motive (s : Situation) : Motive := ⟨s.threat,penalty s,1⟩
def fear (s : Situation) := penalty s < s.threat
theorem exposure (s : Situation) :
    fear s ↔ Rational (motive s) .breakWord ∧
    ¬Assured grain (fun _ : Unit => True) (fun _ => motive s) := by
  simp [fear,breach_iff,assurance_iff,motive]
  omega

structure History where
  start : Situation
  later : List Situation
def formed (r : Reading) (h : History) := r = words ∨ ¬ fear h.start
def deficit (s : Situation) := s.threat - penalty s
def fresh (h : History) := ∃ s ∈ h.later, deficit h.start < deficit s
def void (r : Reading) (h : History) := formed r h ∧ fresh h
def live (r : Reading) (h : History) := formed r h ∧ ¬void r h
def due (r : Reading) (h : History) (accepted : Bool) :=
  live r h ∨ (r = received ∧ accepted = true)
theorem survives (r : Reading) (h : History) :
    live r h ↔ formed r h ∧ ∀ s ∈ h.later, deficit s ≤ deficit h.start := by
  simp [live,void,fresh]
  grind
theorem track (r : Reading) (h : History) (a : ¬fear h.start) :
    live r h ↔ ∀ s ∈ h.later, ¬fear s := by
  rw [survives]
  unfold formed
  unfold fear deficit at *
  grind
theorem extra (h : History) (accepted : Bool) :
    (due received h accepted ∧ ¬due trust h accepted) ↔
    accepted = true ∧ (fear h.start ∨ ∃ s ∈ h.later, fear s) := by
  by_cases a : fear h.start
  · simp [due,live,formed,a]
  simp [due,track _ _ a,a]; grind

def unsafeStart : Situation := ⟨false,0,2⟩
def secure : Situation := ⟨true,2,1⟩
def original : History := ⟨unsafeStart,[]⟩
def successor (n : Nat) : Situation := ⟨true,n,2⟩
def transition (n : Nat) : History := ⟨secure,[successor n]⟩

theorem known (r : Reading) : due r original false ↔ r = words := by
  simp [due,live,formed,void,fresh,original,unsafeStart,deficit,fear,penalty]
theorem repeated (r : Reading) (s : Situation) :
    ¬void r ⟨s,[s]⟩ := by simp [void,fresh]
theorem support (r : Reading) (n : Nat) :
    (void r (transition n) ↔ n < 2) ∧ (due r (transition n) false ↔ 2 ≤ n) := by
  simp [due,live,formed,void,fresh,transition,secure,successor,deficit,fear,penalty]; omega
theorem return_debt (r : Reading) : due r original true ↔ r ≠ trust := by
  cases r <;> simp [due,live,formed,void,fresh,original,unsafeStart,deficit,fear,penalty]

def collapse : Situation := ⟨false,0,2⟩
theorem loss (r : Reading) : void r ⟨secure,[collapse]⟩ := by
  simp [void,formed,fresh,secure,collapse,deficit,fear,penalty]
theorem paper (r : Reading) :
    (successor 1).authorized = true ∧ void r (transition 1) ∧ ¬due r (transition 1) false :=
  ⟨rfl,(support r 1).1.mpr (by decide),fun h => Nat.not_le_of_gt (by decide)
    ((support r 1).2.mp h)⟩
theorem strong (r : Reading) :
    (successor 2).support = secure.support ∧ secure.threat < (successor 2).threat ∧
    ¬void r (transition 2) ∧ due r (transition 2) false :=
  ⟨rfl,by decide,fun h => Nat.lt_irrefl _ ((support r 2).1.mp h),
   (support r 2).2.mpr (by decide)⟩
theorem no_revival (r : Reading) (h : History) (l : List Situation) (a : void r h) :
    void r {h with later := h.later ++ l} := by
  obtain ⟨f,s,m,t⟩ := a
  exact ⟨f,s,List.mem_append_left _ m,t⟩
theorem gap (r : Reading) :
    ¬due r ⟨secure,[collapse,successor 2]⟩ false ∧ due r (transition 2) false := by
  have v : void r ⟨secure,[collapse,successor 2]⟩ :=
    no_revival r _ [successor 2] (loss r)
  exact ⟨fun d => (d.resolve_right (fun t => Bool.noConfusion t.2)).2 v,(strong r).2.2.2⟩

theorem improvement :
    fear unsafeStart ∧ fear (successor 1) ∧ successor 1 ≠ unsafeStart ∧
    live words ⟨unsafeStart,[successor 1]⟩ ∧ ¬formed trust ⟨unsafeStart,[successor 1]⟩ := by
  simp [survives,formed,unsafeStart,successor,fear,deficit,penalty]
theorem after_collapse :
    void received ⟨secure,[collapse]⟩ ∧ due received ⟨secure,[collapse]⟩ true ∧
    ¬due trust ⟨secure,[collapse]⟩ true :=
  ⟨loss _,.inr ⟨rfl,rfl⟩,fun d =>
    (d.resolve_right (fun h => by cases h.1)).2 (loss _)⟩

end Comparison

end Philosophy.Arguments.Covenants
end
