module

public import Init

/-!
# What a reason supports

Artemov, Fitting and Studer, SEP *Justification Logic* §§2.2, 3.5, 6.
This single-world fragment uses explicit evidence variables, application
and sum. The modular evaluation of t : F asks whether the term supports
that syntactic formula. Factivity is a separate condition.

Application and sum impose lower bounds on the evidence available.
The generated examples choose the least sets satisfying both bounds
for the given variables. They assume no constant specification.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Justification

inductive Term where
  | var (i : Nat)
  | app (rule argument : Term)
  | sum (left right : Term)

inductive Formula where
  | atom (i : Nat)
  | bot
  | imp (premise conclusion : Formula)
  | reason (t : Term) (claim : Formula)

open Formula Term

structure Model where
  value : Nat → Prop
  supports : Term → Formula → Prop
  application : ∀ {s t p q}, supports s (imp p q) → supports t p → supports (app s t) q
  left : ∀ {s t p}, supports s p → supports (sum s t) p
  right : ∀ {s t p}, supports t p → supports (sum s t) p

def holds (m : Model) : Formula → Prop
  | atom i => m.value i
  | bot => False
  | imp p q => holds m p → holds m q
  | reason t p => m.supports t p

def Factive (m : Model) := ∀ t p, m.supports t p → holds m p

/-- Chain two justified implications with a justified input. This works
in every model, including models whose evidence is fallible. -/
theorem chain {m : Model} {s t u : Term} {p q r : Formula}
    (first : holds m (reason s (imp p q)))
    (next : holds m (reason t (imp q r)))
    (input : holds m (reason u p)) :
    holds m (reason (app t (app s u)) r) :=
  m.application next (m.application first input)

abbrev Base := Nat → Formula → Prop

def generated (e : Base) : Term → Formula → Prop
  | var i, p => e i p
  | app s t, q => ∃ p, generated e s (imp p q) ∧ generated e t p
  | sum s t, p => generated e s p ∨ generated e t p

def model (v : Nat → Prop) (e : Base) : Model where
  value := v
  supports := generated e
  application h k := ⟨_,h,k⟩
  left h := .inl h
  right h := .inr h

/-- There is no hidden inference in a generated term. Every assignment
respecting the rules and the inputs must include its conclusions. -/
theorem least {m : Model} {e : Base} (covers : ∀ i p, e i p → m.supports (var i) p)
    (t : Term) (p : Formula) (h : generated e t p) : m.supports t p := by
  induction t generalizing p with
  | var i => exact covers i p h
  | app s t ih jh =>
    obtain ⟨q,k,l⟩ := h
    exact m.application (ih _ k) (jh _ l)
  | sum s t ih jh =>
    exact Or.elim h (fun l => m.left (ih _ l)) (fun r => m.right (jh _ r))

/-- For generated evidence it suffices to check the initial reasons.
A model with extra support on a compound term needs a separate check. -/
theorem factive_iff (v : Nat → Prop) (e : Base) :
    Factive (model v e) ↔ ∀ i p, e i p → holds (model v e) p := by
  constructor
  · exact fun h i p => h (var i) p
  intro ok t p h
  change generated e t p at h
  induction t generalizing p with
  | var i => exact ok i p h
  | app s t ih jh =>
    obtain ⟨q,k,l⟩ := h
    exact (show holds _ q → holds _ p from ih _ k) (jh _ l)
  | sum s t ih jh => exact Or.elim h (ih _) (jh _)

/-! ## A divisibility proof

The variables supply a computation about 24 and two arithmetic rules.
The object language treats the three divisibility claims as atoms.
Their interpretation allows an independent check of the inputs.
-/
namespace Divisibility
def twelve := atom 12
def six := atom 6
def three := atom 3
def check := var 0
def halve := var 1
def halveAgain := var 2

def inputs : Base
  | 0, p => p = twelve
  | 1, p => p = imp twelve six
  | 2, p => p = imp six three
  | _, _ => False

def proofModel := model (fun n => n ∣ 24) inputs
def certificate := app halveAgain (app halve check)

/-- The very same expression works with every multiple of twelve.
The proof checks truth of all supported claims, including compounds. -/
theorem reliable (n : Nat) (h : 12 ∣ n) :
    Factive (model (fun k => k ∣ n) inputs) := by
  apply (factive_iff _ _).mpr
  intro i p hp
  match i with
  | 0 => rw [show p = twelve from hp]; exact h
  | 1 =>
    rw [show p = imp twelve six from hp]
    change 12 ∣ n → 6 ∣ n
    exact Nat.dvd_trans (by decide)
  | 2 =>
    rw [show p = imp six three from hp]
    change 6 ∣ n → 3 ∣ n
    exact Nat.dvd_trans (by decide)
  | _ + 3 => contradiction

theorem divides_twenty_four :
    holds proofModel (reason certificate three) ∧
    Factive proofModel ∧ holds proofModel three := by
  have h : holds proofModel (reason certificate three) :=
    chain (m := proofModel) (s := halve) (t := halveAgain) (u := check)
      (p := twelve) (q := six) (r := three) rfl rfl rfl
  have ok := reliable 24 (by decide)
  exact ⟨h,ok,ok _ _ h⟩

/-- A sum carries both implications without applying them. One
application to the input yields the intermediate result only. Reusing
the sum once more suffices, whereas reversing application fails. -/
def rules := sum halve halveAgain

theorem toolbox :
    holds proofModel (reason (app rules check) six) ∧
    ¬holds proofModel (reason (app rules check) three) ∧
    holds proofModel (reason (app rules (app rules check)) three) ∧
    ¬holds proofModel (reason (app check rules) six) := by
  have first : proofModel.supports rules (imp twelve six) :=
    proofModel.left (s := halve) (t := halveAgain) rfl
  have second : proofModel.supports rules (imp six three) :=
    proofModel.right (s := halve) (t := halveAgain) rfl
  have k := proofModel.application first (show proofModel.supports check twelve from rfl)
  refine ⟨k,?_,proofModel.application second k,?_⟩
  · rintro ⟨p,h,g⟩
    have id : p = twelve := g
    subst p
    change imp twelve three = imp twelve six ∨ imp twelve three = imp six three at h
    rcases h with h | h
    · exact (by decide : 3 ≠ 6) (Formula.atom.inj (Formula.imp.inj h).2)
    · exact (by decide : 12 ≠ 6) (Formula.atom.inj (Formula.imp.inj h).1)
  · rintro ⟨p,h,_⟩
    exact Formula.noConfusion (show imp p six = atom 12 from h)
end Divisibility

/-! ## Russell's surname example

Following Artemov (2008), §6.1, via SEP §6. A correct and a mistaken
identification both support the initial B. We test the local material
implication for each reason. A false valuation tests entailment from
weaker premises and makes no assertion about the historical surname.
-/
namespace Russell
def initial := atom 0
def mistaken := var 0
def correct := var 1

def localTruth (t : Term) := imp (reason t initial) initial
def remaining (m : Model) :=
  holds m (reason mistaken initial) ∧ holds m (localTruth correct)

/-- The implication for the mistaken reason follows without even
consulting that reason, once the correct one settles the fact. -/
theorem induced {m : Model} (good : holds m (reason correct initial))
    (sound : holds m (localTruth correct)) : holds m (localTruth mistaken) :=
  fun _ => (show holds m (reason correct initial) → holds m initial from sound) good

def reports (available : Prop) : Base :=
  fun i p => p = initial ∧ (i = 0 ∨ (i = 1 ∧ available))

/-- The stronger assumptions have a model. Once support by the correct
reason is dropped, the remaining assumptions have a countermodel. -/
theorem surname :
    (∃ m, remaining m ∧ holds m (reason correct initial) ∧ holds m (localTruth mistaken)) ∧
    (∃ m, remaining m ∧ ¬holds m (reason correct initial) ∧ ¬holds m (localTruth mistaken)) := by
  let rich := model (fun _ => True) (reports True)
  let lean := model (fun _ => False) (reports False)
  have h : holds rich (reason correct initial) := ⟨rfl,.inr ⟨rfl,trivial⟩⟩
  have w : holds lean (reason mistaken initial) := ⟨rfl,.inl rfl⟩
  have missing : ¬holds lean (reason correct initial) := by
    rintro ⟨_,h⟩
    exact h.elim (by decide : 1 ≠ 0) And.right
  exact ⟨⟨rich,⟨⟨rfl,.inl rfl⟩,fun _ => trivial⟩,h,induced h (fun _ => trivial)⟩,
    ⟨lean,⟨w,missing⟩,missing,fun bad => (show holds lean (reason mistaken initial) →
      holds lean initial from bad) w⟩⟩
end Russell

end Philosophy.Logic.Studies.Justification
end
