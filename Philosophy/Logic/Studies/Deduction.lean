module

public import Philosophy.Logic.Persistence

/-!
# What can a temporary assumption buy?

Our reconstruction of the introduction, elimination and discharge rules in
Pelletier and Hazen, SEP *Natural Deduction Systems in Logic*, §§2.1–2.2,
uses reusable assumptions and intuitionistic absurdity elimination.
Compare Gentzen, *Investigations into Logical Deduction*, trans. Szabo,
pp. 293–294, on implication introduction and the distinction of cases.
The proof trees are indexed by their open assumptions. Negation abbreviates
implication to absurdity. There is no primitive rule of classical reductio.

For semantics see Kripke, *Semantical Analysis of Intuitionistic Logic I*,
§1, and Moschovakis, SEP *Intuitionistic Logic*, §5.1. We allow preorders.
The three-world countermodels have a root and two terminal
successors. Masks 2 and 4 select opposite successors, 6 selects both,
7 includes the root too and 0 selects nothing. Soundness uses no size bound.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Deduction

open Philosophy.Logic.Persistence
open Form

/-- In a subproof, the temporary assumption goes at the head of the list. -/
inductive Proves : List Form → Form → Prop where
  | hyp {Γ p} : p ∈ Γ → Proves Γ p
  | imp_intro {Γ p q} : Proves (p :: Γ) q → Proves Γ (imp p q)
  | imp_elim {Γ p q} : Proves Γ (imp p q) → Proves Γ p → Proves Γ q
  | conj_intro {Γ p q} : Proves Γ p → Proves Γ q → Proves Γ (conj p q)
  | left {Γ p q} : Proves Γ (conj p q) → Proves Γ p
  | right {Γ p q} : Proves Γ (conj p q) → Proves Γ q
  | disj_left {Γ p q} : Proves Γ p → Proves Γ (disj p q)
  | disj_right {Γ p q} : Proves Γ q → Proves Γ (disj p q)
  | disj_elim {Γ p q r} : Proves Γ (disj p q) →
      Proves (p :: Γ) r → Proves (q :: Γ) r → Proves Γ r
  | absurd {Γ p} : Proves Γ bot → Proves Γ p

variable {Γ Δ : List Form} {p q r : Form}

theorem sound (d : Proves Γ p) : valid Γ p := by
  induction d with
  | hyp h => exact valid.use h
  | imp_intro _ ih => exact valid.intro_imp ih
  | imp_elim _ _ f a => exact fun m w h => f m w h w (m.refl w) (a m w h)
  | conj_intro _ _ a b => exact valid.both a b
  | left _ ih => exact fun m w h => (ih m w h).1
  | right _ ih => exact fun m w h => (ih m w h).2
  | disj_left _ ih => exact valid.take_left ih
  | disj_right _ ih => exact valid.take_right ih
  | disj_elim _ _ _ split l r =>
    exact fun m w h => Or.elim (split m w h)
      (fun a => l m w (add h a)) (fun b => r m w (add h b))
  | absurd _ ih => exact fun m w h => False.elim (ih m w h)

/-- Extra assumptions stay in scope under each discharge. -/
theorem weaken (d : Proves Γ p) (sub : Γ ⊆ Δ) : Proves Δ p := by
  have lift {A B : List Form} (h : A ⊆ B) (a : Form) : a :: A ⊆ a :: B := by
    intro x hx
    cases hx with
    | head => exact .head _
    | tail _ k => exact .tail _ (h k)
  induction d generalizing Δ with
  | hyp h => exact .hyp (sub h)
  | imp_intro _ ih => exact .imp_intro (ih (lift sub _))
  | imp_elim _ _ f a => exact .imp_elim (f sub) (a sub)
  | conj_intro _ _ a b => exact .conj_intro (a sub) (b sub)
  | left _ ih => exact .left (ih sub)
  | right _ ih => exact .right (ih sub)
  | disj_left _ ih => exact .disj_left (ih sub)
  | disj_right _ ih => exact .disj_right (ih sub)
  | disj_elim _ _ _ split l r =>
    exact .disj_elim (split sub) (l (lift sub _)) (r (lift sub _))
  | absurd _ ih => exact .absurd (ih sub)

/-! ## Natural deduction -/

/-- Closing a subproof records its dependency. Reopening it requires
bringing the conditional into the larger context before applying it. -/
theorem discharge : Proves (p :: Γ) q ↔ Proves Γ (imp p q) := by
  refine ⟨.imp_intro, fun d => .imp_elim (weaken d ?_) (.hyp (.head _))⟩
  exact fun _ h => .tail _ h

/-- Either sensor fired. Both wiring rules are needed in general to infer
the alarm. With only the first rule the second sensor can fire in silence. -/
theorem alarm :
    (∀ p q r, Proves [disj p q, imp p r, imp q r] r) ∧
    ¬Proves [disj (atom 0) (atom 1), imp (atom 0) (atom 2)] (atom 2) := by
  constructor
  · intro p q r
    refine .disj_elim (.hyp (.head _)) ?_ ?_
    · exact .imp_elim (.hyp (.tail _ (.tail _ (.head _)))) (.hyp (.head _))
    · exact .imp_elim (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _))
  · exact fun d => counter [0, 7, 0] rfl (sound d)

def deny (p : Form) := imp p bot

/-- Discharge p, then ¬q. Reversing the inference fails when p is known
now and q becomes known on both branches only later. -/
theorem contraposition :
    (∀ p q, Proves [imp p q] (imp (deny q) (deny p))) ∧
    ¬Proves [imp (deny (atom 1)) (deny (atom 0))] (imp (atom 0) (atom 1)) := by
  constructor
  · intro p q
    exact .imp_intro (.imp_intro (.imp_elim (.hyp (.tail _ (.head _)))
      (.imp_elim (.hyp (.tail _ (.tail _ (.head _)))) (.hyp (.head _)))))
  · exact fun d => counter [7, 6] rfl (sound d)

/-! ## Intuitionistic logic -/

def decision (p : Form) := disj p (deny p)

/-- A refutation of the disjunction would already give its right disjunct.
The fork with p on the west branch alone refutes even weak excluded middle. -/
theorem double_negated_decision :
    (∀ p, Proves [] (deny (deny (decision p)))) ∧
    ¬Proves [] (decision (atom 0)) ∧ ¬Proves [] (decision (deny (atom 0))) := by
  refine ⟨fun p => .imp_intro ?_, fun d => counter [2] rfl (sound d),
    fun d => counter [2] rfl (sound d)⟩
  have np : Proves [deny (decision p)] (deny p) :=
    .imp_intro (.imp_elim (.hyp (.tail _ (.head _))) (.disj_left (.hyp (.head _))))
  exact .imp_elim (.hyp (.head _)) (.disj_right np)

/-- One local decision suffices for double negation elimination on p.
With only future evidence for p the unrestricted rule fails. -/
theorem stability_with_decision :
    (∀ p, Proves [decision p] (imp (deny (deny p)) p)) ∧
    ¬Proves [] (imp (deny (deny (atom 0))) (atom 0)) := by
  constructor
  · intro p
    refine .imp_intro (.disj_elim (.hyp (.tail _ (.head _))) (.hyp (.head _)) ?_)
    exact .absurd (.imp_elim (.hyp (.tail _ (.head _))) (.hyp (.head _)))
  · exact fun d => counter [6] rfl (sound d)

/-- On a line, a failure of p → q forces q → p by persistence.
The classical case split here belongs to the metatheory of frames.
The two opposite branches of the fork defeat both implications. -/
theorem linear_futures :
    (∀ (m : Model) (w : m.W),
      (∀ u v, m.sees w u → m.sees w v → m.sees u v ∨ m.sees v u) →
      ∀ p q, holds m (disj (imp p q) (imp q p)) w) ∧
    ¬valid [] (disj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) := by
  refine ⟨?_, counter [2, 4] rfl⟩
  intro m w line p q
  cases Classical.em (holds m (imp p q) w) with
  | inl h => exact Or.inl h
  | inr h =>
    refine Or.inr ?_
    intro v hv qv
    apply Classical.byContradiction
    intro missing
    apply h
    intro u hu pu
    cases line u v hu hv with
    | inl e => exact False.elim (missing (persists p e pu))
    | inr e => exact persists q e qv

end Philosophy.Logic.Studies.Deduction
