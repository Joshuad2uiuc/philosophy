module

public import Philosophy.Arguments.Zombies.Reconstruction

/-!
# Chalmers — Philosophical zombies

Which full duplicates would refute physical necessitation, and when is the Russellian
explanation for their absence independently warranted?
-/

@[expose] public section
namespace Philosophy.Arguments.Zombies

namespace Comparison
open Reconstruction

inductive W where | actual | shown | hidden deriving DecidableEq
open W
abbrev M := Space W W Unit Bool Unit
def worlds (showSame hideSame : Bool) : M where
  actual := actual
  base w := w
  mark _ := ()
  shape _ := ()
  filler | actual => true | shown => showSame | hidden => hideSame
  minimal _ := True
  minimalHere := trivial
  experience _ w := w = actual

def displays (m : M) := m.q2 m.here ∧ m.Structural shown ∧ ¬m.q2 shown

theorem displayed (x y : Bool) :
    displays (worlds x y) ∧ (worlds x y).One demand ∧
    ((worlds x y).Full shown ↔ x = true) ∧
    ((worlds x y).Fixed (worlds x y).q2 ↔ x = false ∧ y = false) := by
  refine ⟨⟨rfl,⟨rfl,trivial⟩,fun h => W.noConfusion (h : shown = actual)⟩,
    ⟨shown, ((worlds x y).primary_test _).mpr ⟨⟨rfl,trivial⟩,rfl,fun h => W.noConfusion (h : shown = actual)⟩⟩,
    ⟨fun k => k.2,fun k => ⟨⟨rfl,trivial⟩,k⟩⟩,?_⟩
  constructor
  · intro h
    constructor
    · cases x
      · rfl
      exact W.noConfusion ((h shown ⟨⟨rfl,trivial⟩,rfl⟩).mpr rfl : shown = actual)
    · cases y
      · rfl
      exact W.noConfusion ((h hidden ⟨⟨rfl,trivial⟩,rfl⟩).mpr rfl : hidden = actual)
  rintro ⟨rfl,rfl⟩ w f
  cases w with
  | actual => exact Iff.rfl
  | shown | hidden => exact Bool.noConfusion f.2

theorem modal_rows {m : M} (u : displays m) :
    (m.filler shown = m.filler m.here → m.Two duplicate) ∧
    (m.filler shown ≠ m.filler m.here → ¬holds (m.row shown) duplicate) ∧
    (m.Fixed m.q2 → ¬m.Two duplicate) ∧
    (m.Fixed m.q2 ↔ m.RussellianPattern m.q2) := by
  refine ⟨fun h => ⟨shown,(m.secondary_test _).mpr ⟨⟨u.2.1,h⟩,u.2.2⟩⟩,
    fun h z => h ((m.secondary_test _).mp z).1.2,
    fun f z => (m.modal_commitment u.1).mp z f,?_⟩
  rw [m.pattern_iff u.1]
  exact ⟨fun f => ⟨f,shown,u.2⟩,And.left⟩

-- Grounding facts relate the actual arranged intrinsic basis to Q.
structure Story where
  constitutive : Prop
  causal : Prop
  jointFundamental : Prop
  -- maps an epistemic alternative to transparent basis and experience verdicts
  basis : Bool → Prop
  feels : Bool → Prop

def law : Story := ⟨False,False,True,fun _ => True,fun b => b = true⟩
def made : Story := ⟨True,False,False,fun b => b = true,fun b => b = true⟩
def production : Story := ⟨False,True,True,fun b => b = true,fun b => b = true⟩

def modal (_ : Story) := True
def narrow (s : Story) := s.constitutive
def answer (reading : Story → Prop) (m : M) (s : Story) :=
  m.RussellianPattern m.q2 ∧ reading s
def stable := worlds false false

theorem initial (s : Story) :
    answer modal stable s ∧ (answer narrow stable s ↔ s.constitutive) ∧
    ¬answer narrow stable law ∧ answer narrow stable made ∧ ¬answer narrow stable production := by
  have h := (modal_rows (displayed false false).1).2.2.2.mp
    ((displayed false false).2.2.2.mpr ⟨rfl,rfl⟩)
  exact ⟨⟨h,trivial⟩,⟨And.right,fun k => ⟨h,k⟩⟩,And.right,⟨h,trivial⟩,And.right⟩

def entails (s : Story) := (∃ i, s.basis i) ∧ ∀ i, s.basis i → s.feels i
def broad (s : Story) := narrow s ∨ s.causal ∧ s.jointFundamental ∧ entails s

theorem separation {m : M} (u : displays m) (s : Story) :
    (answer broad m s ∧ ¬answer narrow m s ↔
      m.Fixed m.q2 ∧ ¬s.constitutive ∧ s.causal ∧ s.jointFundamental ∧ entails s) ∧
    ((∀ t, answer modal m t → answer broad m t) ↔ ¬m.Fixed m.q2) := by
  have h := (modal_rows u).2.2.2
  constructor
  · simp only [answer,← h,broad,narrow]
    grind
  constructor
  · intro k f
    have w := (k law ⟨h.mp f,trivial⟩).2
    exact w.elim id (fun z => z.1)
  exact fun nf _ p => (nf (h.mpr p.1)).elim

theorem revision :
    ¬answer broad stable law ∧ answer broad stable made ∧ answer broad stable production ∧
    ¬answer broad stable {production with basis := fun _ => True} ∧
    ¬answer broad stable {production with causal := False} ∧
    ¬answer broad stable {production with jointFundamental := False} ∧
    ¬answer broad stable {production with basis := fun _ => False} := by
  have h := (initial law).1.1
  refine ⟨fun k => k.2.elim id And.left,⟨h,.inl trivial⟩,
    ⟨h,.inr ⟨trivial,trivial,⟨true,rfl⟩,fun _ k => k⟩⟩,?_,?_,?_,?_⟩
  · exact fun k => k.2.elim id (fun z => Bool.noConfusion (z.2.2.2 false trivial))
  · exact fun k => k.2.elim id And.left
  · exact fun k => k.2.elim id (fun z => z.2.1)
  · exact fun k => k.2.elim id (fun z => z.2.2.1.elim (fun _ j => j))

theorem hidden_duplicate (r : Story → Prop) (s : Story) :
    displays (worlds false true) ∧ ¬(worlds false true).Full shown ∧
    ¬ (worlds false true).Fixed (worlds false true).q2 ∧
    ¬ answer r (worlds false true) s ∧ ¬stable.Two duplicate ∧
    (∀ w, stable.diagonal w = (worlds false true).diagonal w) := by
  have d := displayed false true
  have n : ¬ (worlds false true).Fixed (worlds false true).q2 :=
    fun k => Bool.noConfusion (d.2.2.2.mp k).2
  refine ⟨d.1,fun k => Bool.noConfusion (d.2.2.1.mp k),n,fun k => n k.1.1,
    (modal_rows (displayed false false).1).2.2.1 (initial law).1.1.1,?_⟩
  intro w
  funext a
  cases a <;> cases w <;> first | rfl | exact propext (iff_of_true ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

theorem replay {m : M} (u : displays m) (f : m.Fixed m.q2) :
    (∀ s, answer modal m s) ∧
    (∀ s, answer narrow m s ↔ s.constitutive) ∧
    (∀ s, answer broad m s ↔ broad s) ∧
    ¬answer broad m law ∧ ¬answer narrow m law ∧
    answer narrow m made ∧ answer broad m made ∧
    ¬answer narrow m production ∧ answer broad m production := by
  have h := (modal_rows u).2.2.2.mp f
  exact ⟨fun _ => ⟨h,trivial⟩,fun _ => ⟨And.right,fun k => ⟨h,k⟩⟩,
    fun _ => ⟨And.right,fun k => ⟨h,k⟩⟩,fun k => k.2.elim id And.left,And.right,
    ⟨h,trivial⟩,⟨h,.inl trivial⟩,And.right,⟨h,revision.2.2.1.2⟩⟩
end Comparison

end Philosophy.Arguments.Zombies
end
