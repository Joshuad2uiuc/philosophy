module

public import Std

/-!
# Pascal — The wager

Does an infinite reward give me a reason to commit outright instead of letting a coin decide?
-/

@[expose] public section
namespace Philosophy.Arguments.Wager

/-!
# A decision-theoretic reconstruction of Pascal's wager

The file separates lotteries, the extended-value convention, feasible menus
and the act of maximizing. All finite scalars live in an arbitrary linearly
ordered field. The concrete calculations use exact rationals.
-/

open Lean.Grind Std

namespace Reconstruction

structure Chance (R : Type) [Zero R] [OfNat R 1] [LE R] where
  val : R
  lower : 0 ≤ val
  upper : val ≤ 1

/-- Finite, potentially sequential lotteries. The first edge has weight p,
the second has weight 1 − p. Zero-probability branches are allowed. -/
inductive Lottery (R A : Type) [Zero R] [OfNat R 1] [LE R] where
  | sure (x : A)
  | split (p : Chance R) (left right : Lottery R A)

variable {R A B : Type} [Field R] [LE R]

def mix (p : Chance R) (x y : R) : R := p.val * x + (1 - p.val) * y

def expect (f : A → R) : Lottery R A → R
  | .sure x => f x
  | .split p l r => mix p (expect f l) (expect f r)

def thenDraw (k : A → Lottery R B) : Lottery R A → Lottery R B
  | .sure x => k x
  | .split p l r => .split p (thenDraw k l) (thenDraw k r)

def mass (l : Lottery R A) (event : A → Bool) : R :=
  expect (fun a => if event a then 1 else 0) l

theorem mix_const (p : Chance R) (x : R) : mix p x x = x := by
  unfold mix
  grind

theorem expect_const (l : Lottery R A) (x : R) : expect (fun _ => x) l = x := by
  induction l with
  | sure => rfl
  | split p l r ih jh => rw [expect, ih, jh, mix_const]

theorem normalized (l : Lottery R A) : mass l (fun _ => true) = 1 :=
  expect_const l 1

theorem expectation_of_stages (l : Lottery R A) (k : A → Lottery R B) (f : B → R) :
    expect f (thenDraw k l) = expect (fun x => expect f (k x)) l := by
  induction l with
  | sure => rfl
  | split p l r ih jh => rw [thenDraw, expect, ih, jh, expect]

theorem expect_affine (l : Lottery R A) (a b : R) (f g : A → R) :
    expect (fun x => a * f x + b * g x) l = a * expect f l + b * expect g l := by
  induction l with
  | sure => rfl
  | split p l r ih jh =>
    rw [expect, ih, jh, expect, expect]
    unfold mix
    grind

theorem complement (l : Lottery R A) (e : A → Bool) :
    mass l (fun x => !e x) = 1 - mass l e := by
  unfold mass
  induction l with
  | sure x => cases h : e x <;> simp [expect, h] <;> grind
  | split p l r ih jh =>
    rw [expect, ih, jh, expect]
    unfold mix
    grind

section Order

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def certain : Chance R := ⟨1, le_of_lt OrderedRing.zero_lt_one, le_refl 1⟩
def never : Chance R := ⟨0, le_refl 0, le_of_lt OrderedRing.zero_lt_one⟩

theorem mix_nonneg (p : Chance R) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix p x y := by
  have a := OrderedRing.mul_nonneg p.lower hx
  have b := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr p.upper) hy
  unfold mix
  grind

theorem mix_pos_iff (p : Chance R) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < mix p x y ↔ (0 < p.val ∧ 0 < x) ∨ (p.val < 1 ∧ 0 < y) := by
  have a := OrderedRing.mul_nonneg p.lower hx
  have b := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr p.upper) hy
  have hp := p.lower
  have hp' := p.upper
  unfold mix
  constructor
  · intro h
    by_cases l : 0 < p.val ∧ 0 < x
    · exact Or.inl l
    · right
      have z : p.val * x = 0 := by
        have : p.val = 0 ∨ x = 0 := by grind
        grind
      constructor
      · by_cases q : p.val = 1
        · grind
        · grind
      · by_cases q : y = 0
        · grind
        · grind
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · have t := OrderedRing.mul_pos h h'
      grind
    · have t := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr h) h'
      grind

theorem mass_bounds (l : Lottery R A) (e : A → Bool) :
    0 ≤ mass l e ∧ mass l e ≤ 1 := by
  have nonneg (g : A → Bool) : 0 ≤ mass l g := by
    unfold mass
    induction l with
    | sure x =>
      rw [expect]
      split
      · exact le_of_lt OrderedRing.zero_lt_one
      · exact le_refl _
    | split p l r ih jh => exact mix_nonneg p ih jh
  have h := nonneg (fun x => !e x)
  rw [complement, OrderedAdd.sub_nonneg_iff] at h
  exact ⟨nonneg e, h⟩

def reaches (target : A → Bool) : Lottery R A → Prop
  | .sure a => target a = true
  | .split p l r => (0 < p.val ∧ reaches target l) ∨ (p.val < 1 ∧ reaches target r)

theorem positive_iff_reaches (l : Lottery R A) (e : A → Bool) :
    0 < mass l e ↔ reaches e l := by
  induction l with
  | sure x =>
    change 0 < (if e x then (1 : R) else 0) ↔ e x = true
    cases e x
    · exact iff_of_false (Preorder.lt_irrefl _) (by decide)
    · exact iff_of_true OrderedRing.zero_lt_one rfl
  | split p l r ih jh =>
    change 0 < mix p (mass l e) (mass r e) ↔ _
    rw [mix_pos_iff p (mass_bounds l e).1 (mass_bounds r e).1, ih, jh, reaches]

end Order

/-! ## Extended expectations

There is no undefined prize. Undefined is the result of two opposite
infinities both receiving positive probability.
-/

inductive Prize (R : Type) where
  | cash (x : R)
  | gain
  | loss

inductive Value (R : Type) where
  | cash (x : R)
  | gain
  | loss
  | undefined

def gains : Prize R → Bool
  | .gain => true
  | _ => false

def losses : Prize R → Bool
  | .loss => true
  | _ => false

def residual : Prize R → R
  | .cash x => x
  | _ => 0

/-- Weak preference by value. An undefined expectation cannot take part
in a comparison, even with itself. -/
def atLeast : Value R → Value R → Prop
  | .undefined, _ | _, .undefined => False
  | .gain, _ | _, .loss => True
  | .cash x, .cash y => y ≤ x
  | _, _ => False

def MaxEU (feasible : A → Prop) (v : A → Value R) (a : A) : Prop :=
  feasible a ∧ ∀ b, feasible b → atLeast (v a) (v b)

def Required (feasible : A → Prop) (v : A → Value R) (claim : A → Prop) : Prop :=
  (∃ a, MaxEU feasible v a) ∧ ∀ a, MaxEU feasible v a → claim a

omit [Field R] in
theorem undefined_blocks_max {menu : A → Prop} {v : A → Value R}
    {bad : A} (offered : menu bad) (h : v bad = .undefined) :
    ¬ ∃ a, MaxEU menu v a := by
  rintro ⟨a, _, dominates⟩
  have ht := dominates bad offered
  rw [h] at ht
  cases e : v a <;> simp [e, atLeast] at ht ⊢

omit [Field R] in
theorem max_at_gain {menu : A → Prop} {v : A → Value R}
    (allDefined : ∀ a, menu a → v a ≠ .undefined)
    (available : ∃ a, menu a ∧ v a = .gain) (a : A) :
    MaxEU menu v a ↔ menu a ∧ v a = .gain := by
  constructor
  · rintro ⟨ha, h⟩
    obtain ⟨b, hb, hv⟩ := available
    have ht := h b hb
    rw [hv] at ht
    refine ⟨ha, ?_⟩
    cases e : v a <;> simp [e, atLeast] at ht ⊢
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro b hb
    have ok := allDefined b hb
    rw [h]
    cases e : v b <;> simp [e, atLeast] at ok ⊢

section Extended

variable [LT R] [DecidableLT R]

def EU (l : Lottery R (Prize R)) : Value R :=
  if 0 < mass l gains then
    if 0 < mass l losses then .undefined else .gain
  else if 0 < mass l losses then .loss else .cash (expect residual l)

theorem eu_congr {l r : Lottery R (Prize R)}
    (same : ∀ f, expect f l = expect f r) : EU l = EU r := by
  unfold EU mass
  rw [same, same, same]

theorem zero_branch (p : Chance R) (hp : p.val = 0)
    (l r : Lottery R (Prize R)) : EU (.split p l r) = EU r := by
  apply eu_congr
  intro f
  rw [expect]
  unfold mix
  grind

theorem independent_draws (p q : Chance R) (a b c d : Prize R) :
    EU (.split q (.split p (.sure a) (.sure b)) (.split p (.sure c) (.sure d))) =
    EU (.split p (.split q (.sure a) (.sure c)) (.split q (.sure b) (.sure d))) := by
  apply eu_congr
  intro f
  simp only [expect, mix]
  grind

variable [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem gain_iff (l : Lottery R (Prize R)) :
    EU l = .gain ↔ reaches gains l ∧ ¬reaches losses l := by
  rw [← positive_iff_reaches, ← positive_iff_reaches]
  unfold EU
  split <;> split <;> simp_all

theorem conflict_iff (l : Lottery R (Prize R)) :
    EU l = .undefined ↔ reaches gains l ∧ reaches losses l := by
  rw [← positive_iff_reaches, ← positive_iff_reaches]
  unfold EU
  split <;> split <;> simp_all

theorem finite_iff (l : Lottery R (Prize R)) (x : R) :
    EU l = .cash x ↔ ¬reaches gains l ∧ ¬reaches losses l ∧ expect residual l = x := by
  rw [← positive_iff_reaches, ← positive_iff_reaches]
  unfold EU
  split <;> split <;> simp_all

/-- A characterization for any set of feasible choices. The benchmark
requires one available positive infinite expectation. -/
theorem max_by_support (menu : A → Prop) (out : A → Lottery R (Prize R))
    (benchmark : ∃ a, menu a ∧ reaches gains (out a) ∧ ¬reaches losses (out a))
    (a : A) :
    MaxEU menu (fun b => EU (out b)) a ↔
      menu a ∧ reaches gains (out a) ∧
      ∀ b, menu b → ¬(reaches gains (out b) ∧ reaches losses (out b)) := by
  by_cases ok : ∀ b, menu b → EU (out b) ≠ .undefined
  · have h := max_at_gain (v := fun b => EU (out b)) ok (by simpa only [gain_iff] using benchmark) a
    rw [h, gain_iff]
    have clean : ∀ b, menu b → ¬(reaches gains (out b) ∧ reaches losses (out b)) := by
      intro b hb bad
      exact ok b hb ((conflict_iff _).mpr bad)
    exact ⟨fun h => ⟨h.1, h.2.1, clean⟩,
      fun h => ⟨h.1, h.2.1, fun loss => clean a h.1 ⟨h.2.1, loss⟩⟩⟩
  · constructor
    · intro ha
      apply False.elim
      apply ok
      intro b hb h
      exact undefined_blocks_max (v := fun c => EU (out c)) hb h ⟨a, ha⟩
    · intro ha
      apply False.elim
      exact ok (fun b hb h => ha.2.2 b hb ((conflict_iff _).mp h))

end Extended

/-! ## The standard table and the mixed-strategy objection

As in Hájek (2003), f₁ is the payoff for declining if God exists,
f₂ for accepting if God does not exist, and f₃ for declining if God
does not exist. Do not interchange f₁ and f₂ with the SEP notation.
-/

inductive Act where | take | decline
inductive State where | god | absent
structure Stakes (R : Type) where
  f₁ : R
  f₂ : R
  f₃ : R

def conventional (s : Stakes R) : Act → State → Prize R
  | .take, .god => .gain
  | .take, .absent => .cash s.f₂
  | .decline, .god => .cash s.f₁
  | .decline, .absent => .cash s.f₃

def bet (q : Chance R) : Lottery R Act := .split q (.sure .take) (.sure .decline)
def prior (p : Chance R) : Lottery R State := .split p (.sure .god) (.sure .absent)

/-- The prior does not depend on the act. A mixed strategy randomizes
over acts before learning which state obtains. -/
def play (u : Act → A → Prize R) (states : Lottery R A) (q : Chance R) :
    Lottery R (Prize R) :=
  thenDraw (fun a => thenDraw (fun w => .sure (u a w)) states) (bet q)

def standard (s : Stakes R) (p q : Chance R) : Lottery R (Prize R) :=
  play (conventional s) (prior p) q

theorem salvation_mass (s : Stakes R) (p q : Chance R) :
    mass (standard s p q) gains = q.val * p.val := by
  change mix q (mix p 1 0) (mix p 0 0) = _
  unfold mix
  grind

theorem finite_part (s : Stakes R) (p q : Chance R) :
    expect residual (standard s p q) =
      mix q ((1 - p.val) * s.f₂) (mix p s.f₁ s.f₃) := by
  change mix q (mix p 0 s.f₂) (mix p s.f₁ s.f₃) = _
  unfold mix
  grind

section Decision

variable [LT R] [DecidableLT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def score (s : Stakes R) (p q : Chance R) := EU (standard s p q)
def pureMenu (q : Chance R) := q.val = 0 ∨ q.val = 1
def fullMenu (_ : Chance R) := True

theorem standard_gain (s : Stakes R) (p q : Chance R) :
    score s p q = .gain ↔ 0 < q.val ∧ 0 < p.val := by
  rw [score, gain_iff]
  simp [standard, play, prior, bet, thenDraw, conventional, reaches, gains, losses]

theorem standard_defined (s : Stakes R) (p q : Chance R) :
    score s p q ≠ .undefined := by
  rw [score, Ne, conflict_iff]
  simp [standard, play, prior, bet, thenDraw, conventional, reaches, gains, losses]

theorem outright (s : Stakes R) (p : Chance R) (hp : 0 < p.val) :
    score s p certain = .gain ∧ score s p never = .cash (mix p s.f₁ s.f₃) := by
  refine ⟨(standard_gain s p certain).mpr ⟨OrderedRing.zero_lt_one, hp⟩, ?_⟩
  rw [score, finite_iff, finite_part]
  simp only [standard, play, prior, bet, thenDraw, conventional, reaches, gains, losses, never]
  have h0 := Preorder.lt_irrefl (0 : R)
  unfold mix
  grind

theorem zero_probability (s : Stakes R) (q : Chance R) :
    score s never q = .cash (mix q s.f₂ s.f₃) := by
  rw [score, finite_iff, finite_part]
  simp only [standard, play, prior, bet, thenDraw, conventional, reaches, gains, losses, never]
  have h0 := Preorder.lt_irrefl (0 : R)
  unfold mix
  grind

/-- Under positive prior probability the entire menu of maximizers can
be described, including menus where taking the wager outright is infeasible. -/
theorem maximizing_iff (s : Stakes R) (p : Chance R) (hp : 0 < p.val)
    (menu : Chance R → Prop) (eligible : ∃ b, menu b ∧ 0 < b.val) (q : Chance R) :
    MaxEU menu (score s p) q ↔ menu q ∧ 0 < q.val := by
  obtain ⟨b, hb, pos⟩ := eligible
  have ex := (standard_gain s p b).mpr ⟨pos, hp⟩
  rw [max_at_gain (v := score s p) (fun a _ => standard_defined s p a) ⟨b, hb, ex⟩,
      standard_gain, and_iff_left hp]

/-- Exactly when the conventional calculus forces commitment with
probability one, given the feasibility of that commitment. -/
theorem requirement_iff (s : Stakes R) (p : Chance R) (hp : 0 < p.val)
    (menu : Chance R → Prop) (available : menu certain) :
    Required menu (score s p) (fun q => q.val = 1) ↔
      ∀ q, menu q → pureMenu q := by
  have h := maximizing_iff s p hp menu ⟨certain, available, OrderedRing.zero_lt_one⟩
  constructor
  · intro mandated q hq
    rcases PartialOrder.le_iff_lt_or_eq.mp q.lower with pos | z
    · exact Or.inr (mandated.2 q ((h q).mpr ⟨hq, pos⟩))
    · exact Or.inl z.symm
  · intro hm
    refine ⟨⟨certain, (h _).mpr ⟨available, OrderedRing.zero_lt_one⟩⟩, ?_⟩
    intro q opt
    obtain ⟨hq, pos⟩ := (h q).mp opt
    exact (hm q hq).resolve_left (Preorder.ne_of_gt pos)

theorem pure_wager (s : Stakes R) (p : Chance R) (hp : 0 < p.val) :
    Required pureMenu (score s p) (fun q => q.val = 1) :=
  (requirement_iff s p hp pureMenu (Or.inr rfl)).mpr (fun _ h => h)

theorem mixed_objection (s : Stakes R) (p : Chance R) (hp : 0 < p.val)
    (q : Chance R) (hq : 0 < q.val) (hq' : q.val < 1) :
    score s p q = score s p certain ∧ MaxEU fullMenu (score s p) q ∧
    ¬Required fullMenu (score s p) (fun r => r.val = 1) := by
  have opt := (maximizing_iff s p hp fullMenu ⟨q, True.intro, hq⟩ q).mpr ⟨True.intro, hq⟩
  exact ⟨((standard_gain s p q).mpr ⟨hq, hp⟩).trans (outright s p hp).1.symm, opt,
    fun mandate => Preorder.ne_of_lt hq' (mandate.2 q opt)⟩

end Decision

/-! ## Competing deities and opposing infinities -/

inductive Creed where | east | west | neither
inductive Hypothesis where | eastern | western | neither

def worships : Creed → Bool
  | .neither => false
  | _ => true

def rivals (earth : Creed → Hypothesis → R) : Creed → Hypothesis → Prize R
  | .east, .eastern | .west, .western => .gain
  | c, w => .cash (earth c w)

/-- First split on whether either deity exists. Second split on which
one exists conditional on there being one. -/
def manyPrior (t e : Chance R) : Lottery R Hypothesis :=
  .split t (.split e (.sure .eastern) (.sure .western)) (.sure .neither)

def many (earth : Creed → Hypothesis → R) (t e : Chance R) (q : Lottery R Creed) :=
  thenDraw (fun c => thenDraw (fun w => .sure (rivals earth c w)) (manyPrior t e)) q

def severe (s : Stakes R) : Act → State → Prize R
  | .take, .god => .gain
  | .take, .absent => .cash s.f₂
  | .decline, .god => .loss
  | .decline, .absent => .cash s.f₃

section Rivals

variable [LT R] [DecidableLT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [DecidableLT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem many_support (earth : Creed → Hypothesis → R) (t e : Chance R)
    (ht : 0 < t.val) (he : 0 < e.val) (hw : e.val < 1) (q : Lottery R Creed) :
    (reaches gains (many earth t e q) ↔ reaches worships q) ∧
    ¬reaches losses (many earth t e q) := by
  induction q with
  | sure x =>
    cases x <;> simp [many, manyPrior, thenDraw, reaches, worships, rivals, gains,
      losses, ht, he, hw]
  | split d l r ih jh =>
    change (reaches gains (.split d (many earth t e l) (many earth t e r)) ↔ _) ∧
      ¬reaches losses (.split d (many earth t e l) (many earth t e r))
    simp [reaches, ih.1, ih.2, jh.1, jh.2]

/-- Every policy with a positive chance of following either creed is
optimal, whatever the difference between the two positive prior weights. -/
theorem many_gods (earth : Creed → Hypothesis → R) (t e : Chance R)
    (ht : 0 < t.val) (he : 0 < e.val) (hw : e.val < 1) (q : Lottery R Creed) :
    MaxEU (fun _ => True) (fun b => EU (many earth t e b)) q ↔ 0 < mass q worships := by
  have h := many_support earth t e ht he hw
  have benchmark : ∃ a, True ∧ reaches gains (many earth t e a) ∧
      ¬reaches losses (many earth t e a) :=
    ⟨.sure .east, True.intro, (h _).1.mpr rfl, (h _).2⟩
  rw [max_by_support _ _ benchmark, positive_iff_reaches, (h q).1]
  exact ⟨fun x => x.2.1, fun x =>
    ⟨True.intro, x, fun b _ conflict => (h b).2 conflict.2⟩⟩

def severeScore (s : Stakes R) (p q : Chance R) := EU (play (severe s) (prior p) q)

theorem severe_conflict (s : Stakes R) (p : Chance R) (hp : 0 < p.val) (q : Chance R) :
    severeScore s p q = .undefined ↔ 0 < q.val ∧ q.val < 1 := by
  rw [severeScore, conflict_iff]
  simp [severe, play, prior, bet, thenDraw, reaches, gains, losses, hp]

theorem severe_no_max (s : Stakes R) (p : Chance R) (hp : 0 < p.val)
    (q : Chance R) (hq : 0 < q.val) (hq' : q.val < 1) :
    ¬ ∃ a, MaxEU fullMenu (severeScore s p) a :=
  undefined_blocks_max (bad := q) True.intro ((severe_conflict s p hp q).mpr ⟨hq, hq'⟩)

/-- A different rule first removes undefined prospects, so the original
menu determines neither convention. -/
def admitted {X : Type} (v : X → Value R) (x : X) := v x ≠ .undefined

theorem severe_after_filter (s : Stakes R) (p : Chance R) (hp : 0 < p.val) :
    Required (admitted (severeScore s p)) (severeScore s p) (fun q => q.val = 1) := by
  have gain (q : Chance R) : severeScore s p q = .gain ↔ q.val = 1 := by
    rw [severeScore, gain_iff]
    simp [severe, play, prior, bet, thenDraw, reaches, gains, losses, hp]
    have upper := q.upper
    have one := OrderedRing.zero_lt_one (R := R)
    grind
  have best := (gain certain).mpr rfl
  have offered : admitted (severeScore s p) certain := by
    unfold admitted
    rw [best]
    exact nofun
  have char := max_at_gain (menu := admitted (severeScore s p)) (v := severeScore s p)
    (fun _ h => h) ⟨certain, offered, best⟩
  exact ⟨⟨certain, (char _).mpr ⟨offered, best⟩⟩,
    fun q h => (gain q).mp ((char q).mp h).2⟩

end Rivals

/-! ## Finite prizes, probability floors and lexical priority -/

def capped (s : Stakes R) (reward : R) : Act → State → Prize R
  | .take, .god => .cash reward
  | .take, .absent => .cash s.f₂
  | .decline, .god => .cash s.f₁
  | .decline, .absent => .cash s.f₃

def cashScore (s : Stakes R) (reward : R) (p q : Chance R) :=
  mix q (mix p reward s.f₂) (mix p s.f₁ s.f₃)

theorem finite_difference (s : Stakes R) (reward : R) (p : Chance R) :
    mix p reward s.f₂ - mix p s.f₁ s.f₃ =
      p.val * (reward - s.f₁) - (1 - p.val) * (s.f₃ - s.f₂) := by
  unfold mix
  grind

def lexicalScore (s : Stakes R) (e₁ : R) (p q : Chance R) : R × R :=
  (mass (standard s p q) gains, cashScore s e₁ p q)

def lexGE [LT R] (a b : R × R) : Prop :=
  b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)

section Corrections

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem finite_valuation [DecidableLT R] (s : Stakes R) (r : R) (p q : Chance R) :
    EU (play (capped s r) (prior p) q) = .cash (cashScore s r p q) := by
  rw [finite_iff]
  simp [play, capped, prior, bet, thenDraw, reaches, gains, losses, expect, residual, cashScore]

theorem finite_threshold (s : Stakes R) (r : R) (p : Chance R) :
    mix p s.f₁ s.f₃ < mix p r s.f₂ ↔
      (1 - p.val) * (s.f₃ - s.f₂) < p.val * (r - s.f₁) := by
  rw [← OrderedAdd.sub_pos_iff, finite_difference, OrderedAdd.sub_pos_iff]

theorem finite_increasing (s : Stakes R) (r : R) (p : Chance R)
    (h : mix p s.f₁ s.f₃ < mix p r s.f₂) {q q' : Chance R} (step : q.val < q'.val) :
    cashScore s r p q < cashScore s r p q' := by
  have h' := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr step)
    (OrderedAdd.sub_pos_iff.mpr h)
  unfold cashScore
  unfold mix at h' ⊢
  grind

theorem finite_unique (s : Stakes R) (r : R) (p : Chance R) :
    Required fullMenu (fun q => Value.cash (cashScore s r p q)) (fun q => q.val = 1) ↔
      (1 - p.val) * (s.f₃ - s.f₂) < p.val * (r - s.f₁) := by
  rw [← finite_threshold]
  constructor
  · rintro ⟨_, unique⟩
    apply Classical.byContradiction
    intro h
    have le := LinearOrder.le_of_not_lt h
    have bad : MaxEU fullMenu (fun q => Value.cash (cashScore s r p q)) never := by
      refine ⟨True.intro, ?_⟩
      intro b _
      change cashScore s r p b ≤ cashScore s r p never
      have bound := OrderedRing.mul_le_mul_of_nonneg_left le b.lower
      simp only [cashScore, never, mix] at bound ⊢
      grind
    exact Preorder.ne_of_lt OrderedRing.zero_lt_one (unique never bad)
  · intro h
    have top : MaxEU fullMenu (fun q => Value.cash (cashScore s r p q)) certain := by
      refine ⟨True.intro, ?_⟩
      intro b _
      change cashScore s r p b ≤ cashScore s r p certain
      rcases PartialOrder.le_iff_lt_or_eq.mp b.upper with lt | eq
      · exact le_of_lt (finite_increasing s r p h (q := b) (q' := certain) lt)
      · simp only [cashScore, mix, eq, certain]
        exact le_refl _
    refine ⟨⟨certain, top⟩, ?_⟩
    intro b hb
    rcases PartialOrder.le_iff_lt_or_eq.mp b.upper with lt | eq
    · exact False.elim (Preorder.not_ge_of_lt
        (finite_increasing s r p h (q := b) (q' := certain) lt) (hb.2 certain True.intro))
    · exact eq

private theorem larger_positive (c : R) : ∃ b, 0 < b ∧ c < b := by
  have pos := OrderedRing.zero_lt_one (R := R)
  rcases le_total (a := c) (b := 0) with h | h
  · exact ⟨1, pos, lt_of_le_of_lt h pos⟩
  · exact ⟨c + 1, by grind, by grind⟩

/-- One finite reward suffices uniformly for every prior with the stated
strictly positive lower bound. Earthly payoffs can have either sign. -/
theorem uniform_reward (s : Stakes R) (floor : Chance R) (hfloor : 0 < floor.val) :
    ∃ r, ∀ p : Chance R, floor.val ≤ p.val →
      Required fullMenu (fun q => Value.cash (cashScore s r p q)) (fun q => q.val = 1) := by
  obtain ⟨b, hb, hcost⟩ := larger_positive (s.f₃ - s.f₂)
  let premium := b * floor.val⁻¹
  have hprem := OrderedRing.mul_pos hb (Field.IsOrdered.inv_pos_iff.mpr hfloor)
  have exactFloor : floor.val * premium = b := by
    have inv := Field.mul_inv_cancel (Preorder.ne_of_gt hfloor)
    unfold premium
    rw [CommRing.mul_comm b, ← Semiring.mul_assoc, inv, Semiring.one_mul]
  refine ⟨s.f₁ + premium, ?_⟩
  intro p h
  rw [finite_unique]
  have gain := OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt hprem)
  have smaller := OrderedRing.mul_le_mul_of_nonneg_left (le_of_lt hcost)
    (OrderedAdd.sub_nonneg_iff.mpr p.upper)
  have pBound := OrderedRing.mul_pos (lt_of_lt_of_le hfloor h) hb
  unfold premium at *
  grind

/-- Converse quantifier order. When taking the wager is costly if God is
absent, any fixed finite reward can lose for a strictly positive prior. -/
theorem no_uniform_reward (s : Stakes R) (cost : s.f₂ < s.f₃) (r : R) :
    ∃ p : Chance R, 0 < p.val ∧ mix p r s.f₂ < mix p s.f₁ s.f₃ := by
  let c := s.f₃ - s.f₂
  have hc : 0 < c := OrderedAdd.sub_pos_iff.mpr cost
  obtain ⟨x, hx, hgap⟩ := larger_positive (r - s.f₁)
  let b := c + x
  have hb : 0 < b := by unfold b; grind
  let q := c * b⁻¹
  have hq : 0 < q := OrderedRing.mul_pos hc (Field.IsOrdered.inv_pos_iff.mpr hb)
  have exactCost : q * b = c := by
    unfold q
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hb), Semiring.mul_one]
  have small : q < 1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hb).mp
    rw [exactCost, Semiring.one_mul]
    unfold b
    grind
  refine ⟨⟨q, le_of_lt hq, le_of_lt small⟩, hq, ?_⟩
  have gap := OrderedRing.mul_lt_mul_of_pos_left hgap hq
  change q * r + (1 - q) * s.f₂ < q * s.f₁ + (1 - q) * s.f₃
  unfold b c at exactCost
  grind

/-- Lexical refinements retain the probability of the highest good.
All four terrestrial payoffs are allowed to vary. -/
theorem lex_order (s : Stakes R) (e₁ : R) (p : Chance R) (hp : 0 < p.val)
    (q q' : Chance R) :
    lexGE (lexicalScore s e₁ p q) (lexicalScore s e₁ p q') ↔ q'.val ≤ q.val := by
  simp only [lexGE, lexicalScore, salvation_mass]
  constructor
  · rintro (gt | ⟨eq, _⟩)
    · exact le_of_lt ((Field.IsOrdered.mul_lt_mul_iff_of_pos_right hp).mp gt)
    · apply LinearOrder.le_of_not_lt
      intro h
      exact Preorder.ne_of_lt (OrderedRing.mul_lt_mul_of_pos_right h hp) eq
  · intro h
    rcases PartialOrder.le_iff_lt_or_eq.mp h with lt | eq
    · exact Or.inl (OrderedRing.mul_lt_mul_of_pos_right lt hp)
    · right
      simp only [cashScore, mix, eq]
      exact ⟨True.intro, le_refl _⟩

theorem lex_unique (s : Stakes R) (e₁ : R) (p : Chance R) (hp : 0 < p.val)
    (q : Chance R) :
    (∀ b, lexGE (lexicalScore s e₁ p q) (lexicalScore s e₁ p b)) ↔ q.val = 1 := by
  simp only [lex_order s e₁ p hp]
  constructor
  · intro h
    exact le_antisymm q.upper (h certain)
  · intro h b
    rw [h]
    exact b.upper

end Corrections

/-! ## First and last appeals to dominance in fragment 233 -/

def strict (x y : Value R) := atLeast x y ∧ ¬atLeast y x

def sureValue : Prize R → Value R
  | .cash x => .cash x
  | .gain => .gain
  | .loss => .loss

def superdominates (u : Act → State → Prize R) :=
  (∀ w v, atLeast (sureValue (u .take w)) (sureValue (u .decline v))) ∧
  ∃ w, strict (sureValue (u .take w)) (sureValue (u .decline w))

def strictlySuperdominates (u : Act → State → Prize R) :=
  ∀ w v, strict (sureValue (u .take w)) (sureValue (u .decline v))

section Dominance
variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem first_wager (s : Stakes R) (misery : s.f₁ ≤ s.f₃) (noCost : s.f₂ = s.f₃) :
    superdominates (conventional s) := by
  constructor
  · intro w v
    cases w <;> cases v <;> simp [conventional, sureValue, atLeast, noCost, misery]
  · exact ⟨.god, True.intro, nofun⟩

omit [Field R] [OrderedRing R] in
theorem last_wager (s : Stakes R) (misery : s.f₁ ≤ s.f₃) (earthlyGain : s.f₃ < s.f₂) :
    strictlySuperdominates (conventional s) := by
  have h := lt_of_le_of_lt misery earthlyGain
  intro w v
  cases w <;> cases v <;> simp [strict, conventional, sureValue, atLeast] <;> grind

variable [DecidableLT R]

theorem zero_mandate_iff (s : Stakes R) :
    Required pureMenu (score s never) (fun q => q.val = 1) ↔ s.f₃ < s.f₂ := by
  constructor
  · intro mandate
    apply Classical.byContradiction
    intro h
    have h' := LinearOrder.le_of_not_lt h
    have m : MaxEU pureMenu (score s never) never := by
      refine ⟨Or.inl rfl, ?_⟩
      intro b hb
      rw [zero_probability, zero_probability]
      change mix b s.f₂ s.f₃ ≤ mix never s.f₂ s.f₃
      rcases hb with z | o
      · simp only [mix, never, z]
        exact le_refl _
      · simp only [mix, never, o]
        grind
    exact Preorder.ne_of_lt OrderedRing.zero_lt_one (mandate.2 never m)
  · intro h
    have m : MaxEU pureMenu (score s never) certain := by
      refine ⟨Or.inr rfl, ?_⟩
      intro b hb
      rw [zero_probability, zero_probability]
      change mix b s.f₂ s.f₃ ≤ mix certain s.f₂ s.f₃
      rcases hb with z | o
      · simp only [mix, certain, z]
        grind
      · simp only [mix, certain, o]
        exact le_refl _
    refine ⟨⟨certain, m⟩, ?_⟩
    intro a ha
    rcases ha.1 with z | o
    · have bad := ha.2 certain (Or.inr rfl)
      rw [zero_probability, zero_probability] at bad
      change mix certain s.f₂ s.f₃ ≤ mix a s.f₂ s.f₃ at bad
      simp only [mix, certain, z] at bad
      grind
    · exact o

theorem all_priors_iff (s : Stakes R) :
    (∀ p : Chance R, Required pureMenu (score s p) (fun q => q.val = 1)) ↔
    s.f₃ < s.f₂ := by
  constructor
  · exact fun h => (zero_mandate_iff s).mp (h never)
  · intro h p
    rcases PartialOrder.le_iff_lt_or_eq.mp p.lower with pos | z
    · exact pure_wager s p pos
    · have eq : p = never := by
        cases p with
        | mk x low high =>
          change 0 = x at z
          subst x
          rfl
      rw [eq]
      exact (zero_mandate_iff s).mpr h

end Dominance

/-! ## Exact rational tests -/

def half : Chance Rat := ⟨1 / 2, by grind, by grind⟩
def quarter : Chance Rat := ⟨1 / 4, by grind, by grind⟩
def typical : Stakes Rat := ⟨-2, -1, 0⟩

theorem lives :
    mix half 1 (-1) = 0 ∧ mix half 2 (-1) = 1 / 2 ∧ (0 : Rat) < mix half 2 (-1) := by
  simp only [mix, half]
  grind

theorem coin_tie :
    score typical quarter half = score typical quarter certain ∧
    MaxEU fullMenu (score typical quarter) half ∧
    ¬Required fullMenu (score typical quarter) (fun q => q.val = 1) :=
  mixed_objection typical quarter (by unfold quarter; grind) half (by unfold half; grind) (by unfold half; grind)

theorem earthly_cost_reversal :
    score typical never certain = .cash (-1) ∧ score typical never never = .cash 0 ∧
    ¬Required pureMenu (score typical never) (fun q => q.val = 1) := by
  rw [zero_probability, zero_probability, zero_mandate_iff]
  simp only [mix, certain, never, typical]
  grind

theorem superdominance_can_tie :
    superdominates (conventional (⟨-1, 0, 0⟩ : Stakes Rat)) ∧
    ¬Required pureMenu (score (⟨-1, 0, 0⟩ : Stakes Rat) never) (fun q => q.val = 1) :=
  ⟨first_wager _ (by grind) rfl, fun h => (Preorder.lt_irrefl (0 : Rat)) ((zero_mandate_iff _).mp h)⟩

/-- A low prior need not be the hardest if the payoff assigned to
salvation is smaller than that assigned to refusing when God exists. -/
theorem low_prior_alone_insufficient :
    mix quarter 1 0 < mix quarter 0 3 ∧ mix (certain : Chance Rat) 0 3 < mix certain 1 0 := by
  simp only [mix, quarter, certain]
  grind

theorem severe_conventions :
    (¬∃ q, MaxEU fullMenu (severeScore typical quarter) q) ∧
    Required (admitted (severeScore typical quarter)) (severeScore typical quarter)
      (fun q => q.val = 1) :=
  ⟨severe_no_max typical quarter (by unfold quarter; grind) half (by unfold half; grind) (by unfold half; grind),
   severe_after_filter typical quarter (by unfold quarter; grind)⟩

/-! ## Acting, acquiring belief and statistical dependence -/

section Cultivation
variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- An attempt at cultivation succeeds with probability a, and declining
to try leads to belief with probability b. The policy tries with chance q. -/
def effective (a b q : Chance R) : Chance R := by
  refine ⟨mix q a.val b.val, mix_nonneg q a.lower b.lower, ?_⟩
  have h := mix_nonneg q (OrderedAdd.sub_nonneg_iff.mpr a.upper)
    (OrderedAdd.sub_nonneg_iff.mpr b.upper)
  unfold mix at *
  grind

theorem reduce_cultivation [DecidableLT R] (s : Stakes R) (p a b q : Chance R) :
    EU (.split q (standard s p a) (standard s p b)) = score s p (effective a b q) := by
  apply eu_congr
  intro f
  simp only [standard, play, bet, thenDraw, expect, effective, mix]
  grind

theorem practice_helps (a b : Chance R) (helps : b.val < a.val)
    {q q' : Chance R} (step : q.val < q'.val) :
    (effective a b q).val < (effective a b q').val := by
  have pos := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr step)
    (OrderedAdd.sub_pos_iff.mpr helps)
  simp only [effective, mix]
  grind

/-- A more effective practice can be strictly preferred by lexical
priority and tied under the usual infinity convention. -/
theorem trying_vs_declining [DecidableLT R] (s : Stakes R) (e₁ : R)
    (p a b : Chance R) (hp : 0 < p.val) (spontaneous : 0 < b.val) (helps : b.val < a.val) :
    (∀ q, EU (.split q (standard s p a) (standard s p b)) = .gain) ∧
    (∀ q, (∀ x, lexGE (lexicalScore s e₁ p (effective a b q))
      (lexicalScore s e₁ p (effective a b x))) ↔ q.val = 1) := by
  constructor
  · intro q
    rw [reduce_cultivation, standard_gain]
    refine ⟨?_, hp⟩
    change 0 < mix q a.val b.val
    rw [mix_pos_iff q a.lower b.lower]
    rcases PartialOrder.le_iff_lt_or_eq.mp q.lower with h | z
    · exact Or.inl ⟨h, lt_trans spontaneous helps⟩
    · exact Or.inr ⟨z ▸ OrderedRing.zero_lt_one, spontaneous⟩
  · intro q
    simp only [lex_order s e₁ p hp]
    constructor
    · intro h
      rcases PartialOrder.le_iff_lt_or_eq.mp q.upper with lt | eq
      · exact False.elim (Preorder.not_ge_of_lt
          (practice_helps a b helps (q := q) (q' := certain) lt) (h certain))
      · exact eq
    · intro top x
      rcases PartialOrder.le_iff_lt_or_eq.mp x.upper with lt | eq
      · exact le_of_lt (practice_helps a b helps (q := x) (q' := q) (top.symm ▸ lt))
      · simp only [effective, mix, top, eq]
        exact le_refl _

end Cultivation

/-- The same act and state marginals can mask radically different joints.
This is a dependence test, without assuming that the agent observes God. -/
def anti : Lottery Rat (Act × State) :=
  .split half (.sure (.take, .absent)) (.sure (.decline, .god))

def accepts : Act × State → Bool
  | (.take, _) => true
  | _ => false

def theistState : Act × State → Bool
  | (_, .god) => true
  | _ => false

def joint (p q : Chance R) : Lottery R (Act × State) :=
  thenDraw (fun a => thenDraw (fun w => .sure (a, w)) (prior p)) (bet q)

def viaJoint (s : Stakes R) (l : Lottery R (Act × State)) : Lottery R (Prize R) :=
  thenDraw (fun aw => .sure (conventional s aw.1 aw.2)) l

theorem independent_marginals (p q : Chance R) :
    mass (joint p q) accepts = q.val ∧ mass (joint p q) theistState = p.val ∧
    ∀ s, viaJoint s (joint p q) = standard s p q := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · change mix q (mix p 1 1) (mix p 0 0) = _
    unfold mix
    grind
  · change mix q (mix p 1 0) (mix p 1 0) = _
    unfold mix
    grind

theorem dependence_changes_answer (s : Stakes Rat) :
    mass anti accepts = mass (joint half half) accepts ∧
    mass anti theistState = mass (joint half half) theistState ∧
    EU (viaJoint s anti) = .cash (mix half s.f₂ s.f₁) ∧
    EU (viaJoint s (joint half half)) = .gain := by
  obtain ⟨a, g, same⟩ := independent_marginals half half
  rw [a, g, same, finite_iff]
  refine ⟨?_, ?_, ⟨?_, ?_, rfl⟩, (standard_gain s half half).mpr ?_⟩
  · change mix half 1 0 = _
    unfold mix
    grind
  · change mix half 0 1 = _
    simp only [mix, half]
    grind
  · simp [viaJoint, anti, thenDraw, conventional, reaches, gains]
  · simp [viaJoint, anti, thenDraw, conventional, reaches, losses]
  · simp only [half]
    grind

/-! ## Repeated opportunities, discrete time

These are rational sequential limits of exact finite-horizon calculations.
The hazard on round n is conditional on still having declined on every
earlier round. No independence between different rounds is required.
-/

namespace Repetition

abbrev Schedule := Nat → Chance Rat

def survival (h : Schedule) : Nat → Rat
  | 0 => 1
  | n + 1 => survival h n * (1 - (h n).val)

def tendsTo (a : Nat → Rat) (x : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → x - ε < a n ∧ a n < x + ε

theorem survival_bounds (h : Schedule) (n : Nat) :
    0 ≤ survival h n ∧ survival h n ≤ 1 := by
  induction n with
  | zero => rw [survival]; grind
  | succ n ih =>
    have lo := Rat.mul_nonneg ih.1 (OrderedAdd.sub_nonneg_iff.mpr (h n).upper)
    have paid := Rat.mul_nonneg ih.1 (h n).lower
    rw [survival]
    grind

def already (h : Schedule) (n : Nat) : Chance Rat :=
  ⟨1 - survival h n, by have := (survival_bounds h n).2; grind,
    by have := (survival_bounds h n).1; grind⟩

theorem next_round (h : Schedule) (n : Nat) :
    (already h (n+1)).val = mix (already h n) 1 (h n).val := by
  simp only [already, survival, mix]
  grind

private theorem eventually_large (x : Rat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → x ≤ (n : Rat) := by
  refine ⟨x.ceil.toNat, ?_⟩
  intro n h
  rw [← Rat.intCast_natCast, ← Rat.ceil_le_iff]
  omega

/-- A positive floor on the conditional chances forces attrition.
The bound avoids assuming a closed form or a uniform schedule. -/
theorem attrition (h : Schedule) (δ : Rat) (pos : 0 < δ)
    (floor : ∀ n, δ ≤ (h n).val) (n : Nat) :
    survival h n * (1 + (n : Rat) * δ) ≤ 1 := by
  induction n with
  | zero => rw [survival]; grind
  | succ n ih =>
    have s := (survival_bounds h n).1
    have t := Rat.mul_nonneg s (OrderedAdd.sub_nonneg_iff.mpr (floor n))
    have u := Rat.mul_nonneg (Rat.mul_nonneg s (h n).lower)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := n+1)) (le_of_lt pos))
    rw [survival, Rat.natCast_add]
    rw [Rat.natCast_add] at u
    grind

theorem limit_with_floor (h : Schedule) (δ : Rat) (pos : 0 < δ)
    (floor : ∀ n, δ ≤ (h n).val) :
    tendsTo (fun n => (already h n).val) 1 := by
  intro ε he
  obtain ⟨N, hN⟩ := eventually_large (1 / (ε * δ))
  refine ⟨N, ?_⟩
  intro n hn
  have large := Rat.mul_le_mul_of_nonneg_right (hN n hn) (le_of_lt (Rat.mul_pos he pos))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos he pos))] at large
  have positive : 0 < 1 + (n : Rat) * δ := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (le_of_lt pos)
    grind
  have bound := attrition h δ pos floor n
  have small : survival h n < ε := by
    apply (Rat.mul_lt_mul_right positive).mp
    grind
  have s := (survival_bounds h n).1
  simp only [already]
  grind

private theorem sides (n : Nat) : 1 < ((n : Rat) + 2) * (n + 2) := by
  have a := Rat.natCast_nonneg (a := n)
  have b := Rat.mul_nonneg a a
  grind

def decreasing (n : Nat) : Chance Rat :=
  ⟨1 / (((n : Rat) + 2) * (n + 2)), by
     have h : 0 < ((n : Rat) + 2) * (n + 2) := lt_trans (by grind) (sides n)
     apply le_of_lt
     rw [Rat.lt_div_iff h]
     grind, by
     have h : 0 < ((n : Rat) + 2) * (n + 2) := lt_trans (by grind) (sides n)
     apply le_of_lt
     rw [Rat.div_lt_iff h, Rat.one_mul]
     exact sides n⟩

theorem always_positive (n : Nat) : 0 < (decreasing n).val := by
  have h : 0 < ((n : Rat) + 2) * (n + 2) := lt_trans (by grind) (sides n)
  simp only [decreasing, Rat.lt_div_iff h]
  grind

theorem telescoping (n : Nat) :
    survival decreasing n * (2 * ((n : Rat) + 1)) = (n : Rat) + 2 := by
  induction n with
  | zero => rw [survival]; grind
  | succ n ih =>
    have hn := Rat.natCast_nonneg (a := n)
    have hn' : (n : Rat) + 1 ≠ 0 := by grind
    have h : 0 < ((n : Rat) + 2) * (n + 2) := lt_trans (by grind) (sides n)
    have inv : (decreasing n).val * (((n : Rat) + 2) * (n + 2)) = 1 :=
      Rat.div_mul_cancel (Rat.ne_of_gt h)
    rw [survival, Rat.natCast_add]
    have cancel {x y z : Rat} (nz : z ≠ 0) (hx : x * z = y * z) : x = y := by
      have a : (x - y) * z = 0 := by grind
      have b := (Rat.mul_eq_zero.mp a).resolve_right nz
      grind
    apply cancel hn'
    have step := congrArg (fun a => a * ((1 - (decreasing n).val) * ((n : Rat) + 2))) ih
    grind

theorem limit_decreasing :
    tendsTo (fun n => (already decreasing n).val) (1 / 2) := by
  intro ε he
  obtain ⟨N, hN⟩ := eventually_large (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have large := Rat.mul_le_mul_of_nonneg_right (hN n hn) (le_of_lt he)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt he)] at large
  have nnonneg := Rat.natCast_nonneg (a := n)
  have positive : 0 < 2 * ((n : Rat) + 1) := by grind
  have exactValue := telescoping n
  simp only [already]
  constructor <;> apply (Rat.mul_lt_mul_right positive).mp <;> grind

theorem repeated_maxima (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val) :
    (∀ n, MaxEU fullMenu (score s p) (decreasing n)) ∧
    (∀ n, (already decreasing n).val < 1 / 2) ∧
    tendsTo (fun n => (already decreasing n).val) (1 / 2) := by
  refine ⟨fun n => (maximizing_iff s p hp fullMenu
    ⟨certain, True.intro, OrderedRing.zero_lt_one⟩ (decreasing n)).mpr
      ⟨True.intro, always_positive n⟩, ?_, limit_decreasing⟩
  intro n
  have nnonneg := Rat.natCast_nonneg (a := n)
  have positive : 0 < 2 * ((n : Rat) + 1) := by grind
  have exactValue := telescoping n
  simp only [already]
  apply (Rat.mul_lt_mul_right positive).mp
  grind

end Repetition

/-! ## A conditional obstruction to selective scaling

Hájek (2003, pp. 47–48) asks whether enlarging a prize can leave it
unchanged while discounting by a probability can shrink it. Associativity
across reciprocal factors is the extra condition tested here.
-/

section Scaling
variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem reciprocal_scaling (scale : R → A → A) (top : A)
    (unit : scale 1 top = top)
    (compose : ∀ x y, 0 < x → 0 < y → scale x (scale y top) = scale (x * y) top)
    (saturated : ∀ x, 1 ≤ x → scale x top = top)
    (p : Chance R) (pos : 0 < p.val) :
    scale p.val top = top := by
  have high : 1 ≤ p.val⁻¹ := by
    apply LinearOrder.le_of_not_lt
    intro bad
    have cut := OrderedRing.mul_lt_mul_of_pos_left bad pos
    rw [Field.mul_inv_cancel (Preorder.ne_of_gt pos), Semiring.mul_one] at cut
    exact Preorder.not_ge_of_lt cut p.upper
  have eq := compose p.val p.val⁻¹ pos (Field.IsOrdered.inv_pos_iff.mpr pos)
  rw [saturated p.val⁻¹ high, Field.mul_inv_cancel (Preorder.ne_of_gt pos), unit] at eq
  exact eq

/-- This alternative caps every multiplication at the unit prize. -/
def clip (x y : Rat) : Rat := if x * y ≤ 1 then x * y else 1

theorem clipped_failure :
    (∀ x : Rat, 1 ≤ x → clip x 1 = 1) ∧ clip (1 / 2) 1 < 1 ∧
    clip (1 / 2) (clip 2 1) ≠ clip ((1 / 2) * 2) 1 := by
  unfold clip
  grind

end Scaling

/-! ## Test the infinity convention against independent finite caps

Replace positive infinity by H and negative infinity by −L. Both caps
may increase without bound independently. All calculations below use
ordinary field arithmetic, before any classification by EU.
-/

def cut (high low : R) : Prize R → R
  | .gain => high
  | .loss => -low
  | .cash x => x

def truncated (l : Lottery R (Prize R)) (high low : R) :=
  expect (cut high low) l

theorem truncation_formula (l : Lottery R (Prize R)) (high low : R) :
    truncated l high low =
      expect residual l + high * mass l gains - low * mass l losses := by
  unfold truncated mass
  induction l with
  | sure x => cases x <;> simp only [expect, cut, gains, losses, residual] <;> grind
  | split p l r ih jh =>
    simp only [expect, ih, jh, mix]
    grind

theorem standard_truncation (s : Stakes R) (p q : Chance R) (high low : R) :
    truncated (standard s p q) high low = cashScore s high p q := rfl

section Caps
variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- For every target, both cap magnitudes eventually make the value
exceed it, however their subsequent choices are coordinated. -/
def divergesUp (f : R → R → R) : Prop :=
  ∀ y, ∃ bound, 0 < bound ∧ ∀ h l, bound ≤ h → bound ≤ l → y < f h l

private theorem surpass (a y : R) (ha : 0 < a) :
    ∃ b, 0 < b ∧ y < b * a := by
  obtain ⟨x, hx, hxy⟩ := larger_positive y
  refine ⟨x * a⁻¹, OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr ha), ?_⟩
  rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt ha), Semiring.mul_one]
  exact hxy

private theorem linear_limit (r g d : R) (hg : 0 ≤ g) (hd : 0 ≤ d) :
    divergesUp (fun h l => r + h * g - l * d) ↔ 0 < g ∧ ¬0 < d := by
  constructor
  · intro h
    obtain ⟨b, hb, high⟩ := h r
    have step := high b b (le_refl _) (le_refl _)
    have loss := OrderedRing.mul_nonneg (le_of_lt hb) hd
    constructor
    · rcases PartialOrder.le_iff_lt_or_eq.mp hg with pos | z
      · exact pos
      · rw [← z] at step
        grind
    · intro pos
      obtain ⟨l, hl, huge⟩ := surpass d (b * g) pos
      have bad := high b (b+l) (le_refl _) (by grind)
      grind
  · rintro ⟨pos, hd'⟩ y
    have zd : d = 0 := le_antisymm (LinearOrder.le_of_not_lt hd') hd
    obtain ⟨b, hb, enough⟩ := surpass g (y - r) pos
    refine ⟨b, hb, ?_⟩
    intro h l hh _
    have step := OrderedRing.mul_le_mul_of_nonneg_right hh hg
    rw [zd]
    grind

variable [DecidableLT R]

theorem positive_truncation_iff (l : Lottery R (Prize R)) :
    divergesUp (truncated l) ↔ EU l = .gain := by
  have eq : truncated l = fun h d =>
      expect residual l + h * mass l gains - d * mass l losses :=
    funext fun h => funext fun d => truncation_formula l h d
  rw [eq, linear_limit _ _ _ (mass_bounds l gains).1 (mass_bounds l losses).1, gain_iff,
      positive_iff_reaches, positive_iff_reaches]

theorem negative_truncation_iff (l : Lottery R (Prize R)) :
    divergesUp (fun d h => -truncated l h d) ↔ EU l = .loss := by
  have eq : (fun d h => -truncated l h d) = fun d h =>
      -expect residual l + d * mass l losses - h * mass l gains := by
    funext d h
    rw [truncation_formula]
    grind
  rw [eq, linear_limit _ _ _ (mass_bounds l losses).1 (mass_bounds l gains).1]
  unfold EU
  split <;> split <;> simp_all

theorem finite_truncation (l : Lottery R (Prize R)) (x : R) (h : EU l = .cash x) :
    ∀ high low, truncated l high low = x := by
  rw [finite_iff, ← positive_iff_reaches, ← positive_iff_reaches] at h
  have g := le_antisymm (LinearOrder.le_of_not_lt h.1) (mass_bounds l gains).1
  have d := le_antisymm (LinearOrder.le_of_not_lt h.2.1) (mass_bounds l losses).1
  intro high low
  rw [truncation_formula, g, d, h.2.2]
  grind

/-- When both signs have positive mass, independent cap choices can
produce any prescribed scalar result arbitrarily far out. -/
theorem indeterminacy_iff (l : Lottery R (Prize R)) :
    EU l = .undefined ↔
      ∀ floor y, 0 ≤ floor → ∃ h d, floor < h ∧ floor < d ∧ truncated l h d = y := by
  rw [conflict_iff, ← positive_iff_reaches, ← positive_iff_reaches]
  let g := mass l gains
  let loss := mass l losses
  let r := expect residual l
  change 0 < g ∧ 0 < loss ↔ _
  constructor
  · rintro ⟨hg, hl⟩ floor y hf
    obtain ⟨extra, hx, huge⟩ := surpass loss (floor * g + r - y) hl
    let d := floor + extra
    let h := (y - r + d * loss) * g⁻¹
    have htimes : h * g = y - r + d * loss := by
      unfold h
      rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hg), Semiring.mul_one]
    have positive := OrderedRing.mul_nonneg hf (le_of_lt hl)
    refine ⟨h, d, ?_, ?_, ?_⟩
    · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hg).mp
      unfold d at *
      grind
    · unfold d
      grind
    · rw [truncation_formula]
      change r + h * g - d * loss = y
      grind
  · intro force
    have one := OrderedRing.zero_lt_one (R := R)
    constructor
    · obtain ⟨h, d, _, hd, step⟩ := force 0 (r+1) (le_refl _)
      rw [truncation_formula] at step
      change r + h * g - d * loss = r+1 at step
      have nonneg := OrderedRing.mul_nonneg (le_of_lt hd) (mass_bounds l losses).1
      change 0 ≤ d * loss at nonneg
      rcases PartialOrder.le_iff_lt_or_eq.mp (mass_bounds l gains).1 with pos | z
      · exact pos
      · change 0 = g at z
        rw [← z, Semiring.mul_zero] at step
        grind
    · obtain ⟨h, d, hh, _, step⟩ := force 0 (r-1) (le_refl _)
      rw [truncation_formula] at step
      change r + h * g - d * loss = r-1 at step
      have nonneg := OrderedRing.mul_nonneg (le_of_lt hh) (mass_bounds l gains).1
      change 0 ≤ h * g at nonneg
      rcases PartialOrder.le_iff_lt_or_eq.mp (mass_bounds l losses).1 with pos | z
      · exact pos
      · change 0 = loss at z
        rw [← z, Semiring.mul_zero] at step
        grind

/-- The limiting value map need not preserve uniqueness of the optimum.
One cap threshold works simultaneously for all randomized strategies. -/
theorem loss_of_uniqueness (s : Stakes R) (p q : Chance R) (hp : 0 < p.val)
    (hq : 0 < q.val) (notPure : q.val < 1) :
    (∃ bound, 0 < bound ∧ ∀ r, bound ≤ r →
      Required fullMenu (fun a => Value.cash (cashScore s r p a)) (fun a => a.val = 1)) ∧
    (∀ y, ∃ bound, 0 < bound ∧ ∀ r, bound ≤ r → y < cashScore s r p q) ∧
    ¬Required fullMenu (score s p) (fun a => a.val = 1) := by
  have always := (positive_truncation_iff (standard s p certain)).mpr (outright s p hp).1
  have mixed := (positive_truncation_iff (standard s p q)).mpr
    ((standard_gain s p q).mpr ⟨hq, hp⟩)
  obtain ⟨b, hb, enough⟩ := always (mix p s.f₁ s.f₃)
  refine ⟨⟨b, hb, ?_⟩, ?_, (mixed_objection s p hp q hq notPure).2.2⟩
  · intro r hr
    have high := enough r b hr (le_refl _)
    rw [standard_truncation] at high
    rw [finite_unique, ← finite_threshold]
    simp only [cashScore, certain, mix] at high
    unfold mix
    grind
  · intro y
    obtain ⟨c, hc, large⟩ := mixed y
    exact ⟨c, hc, fun r hr => large r c hr (le_refl _)⟩

end Caps

/-! ## Kernel dependencies for every public theorem -/

end Reconstruction

end Philosophy.Arguments.Wager
end
