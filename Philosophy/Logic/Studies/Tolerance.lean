module

public import Philosophy.Logic.Bilateral.Comparison

/-!
# The middle value between two inferences

Marcos, Přenosil and Egré, SEP *Many-Valued Logic* §§2.2, 5.2, describe
the strong Kleene algebra and mixed standards. Compare Cobreros, Egré,
Ripley and van Rooij, *Inferences and Metainferences in ST* (2020), §§1–2.
We use a single conclusion and distinguish a sequent holding at one
valuation from its validity across all allowed valuations.

The existing evidence evaluator represents the middle value by a gap in
K3 and a glut in LP. Here we use the gap representation throughout and
verify the change of representation for LP. A constraint on valuations
can fix a symbol at the middle value. This models a truth constant, with
no truth predicate or theory of self-reference. The examples are ours.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Tolerance

open Philosophy.Logic.Bilateral

inductive Standard where
  | strict | tolerant

open Standard

def accepts : Standard → Evidence → Prop
  | strict => fun e => e.positive = true
  | tolerant => fun e => e.negative = false

variable {α : Type}

/-- A constraint on the valuations of distinguished symbols. -/
abbrev Policy (α : Type) := (α → Evidence) → Prop

def free : Policy α := fun _ => True

def allowed (W : Policy α) (v : α → Evidence) := Admissible Evidence.Consistent v ∧ W v

def passes (left right : Standard) (Γ : Premises α) (p : Formula α) (v : α → Evidence) :=
  (∀ r, Γ r → accepts left (eval v r)) → accepts right (eval v p)

def mixed (left right : Standard) (W : Policy α) (Γ : Premises α) (p : Formula α) :=
  ∀ v, allowed W v → passes left right Γ p v

abbrev ST := @mixed α strict tolerant
abbrev TS := @mixed α tolerant strict

def add (p : Formula α) (Γ : Premises α) : Premises α := fun r => r = p ∨ Γ r

variable {v : α → Evidence} {Γ : Premises α} {p q : Formula α} {W : Policy α}

/-- Strict preservation in the base language is K3. -/
theorem strict_k3 :
    mixed strict strict free Γ p ↔ Entails Evidence.Consistent Γ p :=
  ⟨fun h w m => h w ⟨m.admissible, trivial⟩ m.holds,
   fun h w a b => h w ⟨a.1, b⟩⟩

/-- Keep the endpoints fixed and swap gap with glut. -/
def recode (e : Evidence) : Evidence := ⟨!e.negative, !e.positive⟩

theorem recode_eval (v : α → Evidence) (p : Formula α) :
    eval (recode ∘ v) p = recode (eval v p) := by
  induction p with
  | atom => rfl
  | neg p ih => rw [eval, ih]; rfl
  | conj p q ih ik | disj p q ih ik =>
    simp [eval, ih, ik, recode, Evidence.conj, Evidence.disj]

theorem recode_domain (e : Evidence) :
    (e.Consistent ↔ LP (recode e)) ∧ (LP e ↔ (recode e).Consistent) ∧
    recode (recode e) = e := by
  rcases e with ⟨a, b⟩
  cases a <;> cases b <;> simp [Evidence.Consistent, LP, recode]

theorem recode_pass (v : α → Evidence) (p : Formula α) :
    accepts tolerant (eval v p) ↔ Holds (recode ∘ v) p := by
  simp [Holds, recode_eval, accepts, recode]

/-- Tolerant preservation in the base language is LP. -/
theorem tolerant_lp : mixed tolerant tolerant free Γ p ↔ Entails LP Γ p := by
  constructor
  · intro h w m
    have undo : recode ∘ (recode ∘ w) = w := funext fun i => (recode_domain (w i)).2.2
    have same (r : Formula α) : accepts tolerant (eval (recode ∘ w) r) ↔ Holds w r := by
      rw [recode_pass, undo]
    exact (same p).mp (h _ ⟨fun i => (recode_domain _).2.1.mp (m.admissible i), trivial⟩
      (fun r hr => (same r).mpr (m.holds r hr)))
  · intro h w a b
    exact (recode_pass w p).mpr (h _
      ⟨fun i => (recode_domain _).1.mp (a.1 i), fun r hr => (recode_pass w r).mp (b r hr)⟩)

/-- Complete the middle to false at each atom. This preserves all
definitely true and all definitely false formulas. -/
theorem completion (v : α → Evidence) (a : Admissible Evidence.Consistent v)
    (p : Formula α) : (eval v p).Below (eval (Evidence.ofBool ∘ (Evidence.positive ∘ v)) p) := by
  apply eval_mono
  intro i
  refine ⟨id, fun no => ?_⟩
  change (!(v i).positive) = true
  have h : (v i).positive = false := Bool.eq_false_iff.mpr fun yes => a i ⟨yes, no⟩
  rw [h]
  rfl

theorem strict_to_tolerant (a : Admissible Evidence.Consistent v) (p : Formula α)
    (h : accepts strict (eval v p)) : accepts tolerant (eval v p) := by
  have b := eval_bivalent _ p (show
    Admissible Bivalent (Evidence.ofBool ∘ (Evidence.positive ∘ v)) from fun _ => rfl)
  exact Bool.eq_false_iff.mpr fun no =>
    ((bivalent_iff _).mp b).2 ⟨(completion v a p).1 h, (completion v a p).2 no⟩

/-- Over all valuations of the constant-free fragment, ST and classical
consequence license exactly the same individual inferences. -/
theorem baseST : ST free Γ p ↔ Entails Bivalent Γ p := by
  constructor
  · intro h v m
    have neg : (eval v p).negative = false :=
      h v ⟨fun i => ((bivalent_iff _).mp (m.admissible i)).2, trivial⟩ m.holds
    exact ((bivalent_iff _).mp (eval_bivalent v p m.admissible)).1.resolve_right
      (fun no => Bool.false_ne_true (neg.symm.trans no))
  · intro h v a b
    have yes := h (Evidence.ofBool ∘ (Evidence.positive ∘ v))
      ⟨fun _ => rfl, fun r hr => (completion v a.1 r).1 (b r hr)⟩
    exact Bool.eq_false_iff.mpr fun no =>
      ((bivalent_iff _).mp (eval_bivalent _ p (show
        Admissible Bivalent (Evidence.ofBool ∘ (Evidence.positive ∘ v)) from fun _ => rfl))).2
        ⟨yes, (completion v a.1 p).2 no⟩

theorem base_cut (left : ST free Γ p) (right : ST free (add p Γ) q) : ST free Γ q :=
  baseST.mpr ((baseST.mp left).cut (baseST.mp right))

/-- Test the two sequents and the proposed cut at the *same* valuation.
Failure requires a middle pivot. The original premises must all be
strictly true and the final conclusion must be false. -/
theorem local_failure (v : α → Evidence) (Γ : Premises α) (p q : Formula α) :
    (passes strict tolerant Γ p v ∧ passes strict tolerant (add p Γ) q v ∧
      ¬ passes strict tolerant Γ q v) ↔
    ((∀ r, Γ r → accepts strict (eval v r)) ∧ eval v p = .gap ∧
      ¬ accepts tolerant (eval v q)) := by
  constructor
  · rintro ⟨l, r, bad⟩
    have all : ∀ x, Γ x → accepts strict (eval v x) := by
      intro x hx
      cases e : (eval v x).positive with
      | true => exact e
      | false => exact (bad fun m => False.elim (Bool.false_ne_true (e.symm.trans (m x hx)))).elim
    have no : ¬ accepts tolerant (eval v q) := fun ok => bad fun _ => ok
    have pos : (eval v p).positive = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      apply no
      apply r
      rintro x (rfl | hx)
      · exact yes
      · exact all x hx
    have neg : (eval v p).negative = false := l all
    exact ⟨all, by rw [← show Evidence.mk (eval v p).positive (eval v p).negative = eval v p
      from rfl, pos, neg]; rfl, no⟩
  · rintro ⟨all, gap, no⟩
    refine ⟨fun _ => by rw [gap]; rfl, fun h => ?_, fun ok => no (ok all)⟩
    have t := h p (.inl rfl)
    rw [gap] at t
    exact (Bool.false_ne_true t).elim

/-- TS always composes. Its first conclusion is strong enough to serve
as a premise in the next inference, even under restrictions on valuations. -/
theorem ts_cut (left : TS W Γ p) (right : TS W (add p Γ) q) : TS W Γ q := by
  intro v a h
  apply right v a
  rintro r (rfl | hr)
  · exact strict_to_tolerant a.1 _ (left v a h)
  · exact h r hr

/-- The same middle value that can obstruct local ST cut obstructs TS identity. -/
theorem identity_iff (W : Policy α) (p : Formula α) :
    TS W (fun r => r = p) p ↔ ∀ v, allowed W v → eval v p ≠ .gap := by
  constructor
  · intro h v a gap
    have yes := h v a (by rintro _ rfl; rw [gap]; rfl)
    rw [gap] at yes
    exact Bool.false_ne_true yes
  · intro h v a all
    have no : (eval v p).negative = false := all p rfl
    cases e : eval v p with
    | mk pos neg =>
      rw [e] at no
      change neg = false at no
      cases pos
      · exact (h v a (by rw [e, no]; rfl)).elim
      · rfl

/-- A least admissible valuation decides every TS sequent. Either no
valuation accepts all the premises or all valuations force the conclusion.
This covers free atoms alongside fixed truth constants. -/
theorem leastTS (a : allowed W v) (least : ∀ w, allowed W w → ∀ i, (v i).Below (w i)) :
    TS W Γ p ↔
    (¬ ∃ w, allowed W w ∧ ∀ r, Γ r → accepts tolerant (eval w r)) ∨
    (∀ w, allowed W w → accepts strict (eval w p)) := by
  constructor
  · intro h
    cases yes : (eval v p).positive with
    | true => exact .inr fun w b => (eval_mono (least w b) p).1 yes
    | false =>
      left
      rintro ⟨w, b, premises⟩
      apply Bool.false_ne_true
      apply yes.symm.trans
      apply h v a
      intro r hr
      exact Bool.eq_false_iff.mpr fun neg =>
        Bool.false_ne_true ((show (eval w r).negative = false from premises r hr).symm.trans
          ((eval_mono (least w b) r).2 neg))
  · rintro (bad | yes) w b premises
    · exact (bad ⟨w, b, premises⟩).elim
    · exact yes w b

/-- A fixed symbol has the same prescribed value in every valuation.
Other symbols can take any Kleene value. -/
def constants (c : α → Option Evidence) : Policy α :=
  fun w => ∀ i e, c i = some e → w i = e

/-- Fixing any collection of truth constants still leaves a least
valuation. A TS inference cannot then depend on satisfiable premises. -/
theorem constantsTS (c : α → Option Evidence)
    (ok : ∀ i e, c i = some e → e.Consistent) (Γ : Premises α) (p : Formula α) :
    TS (constants c) Γ p ↔
    (¬ ∃ w, allowed (constants c) w ∧ ∀ r, Γ r → accepts tolerant (eval w r)) ∨
    TS (constants c) (fun _ => False) p := by
  let u := fun i => (c i).getD Evidence.gap
  have a : allowed (constants c) u := by
    constructor
    · intro i
      unfold u
      cases h : c i with
      | none => exact fun x => Bool.false_ne_true x.1
      | some e => exact ok i e h
    · intro i e h
      simp [u, h]
  have low : ∀ w, allowed (constants c) w → ∀ i, (u i).Below (w i) := by
    intro w b i
    unfold u
    cases h : c i with
    | none => exact ⟨fun x => (Bool.false_ne_true x).elim, fun x => (Bool.false_ne_true x).elim⟩
    | some e => rw [b.2 i e h]; exact ⟨id, id⟩
  rw [leastTS a low]
  exact or_congr Iff.rfl ⟨fun h w b _ => h w b, fun h w b => h w b fun _ e => e.elim⟩

theorem all_middle (p : Formula α) : eval (fun _ => .gap) p = .gap := by
  induction p with
  | atom => rfl
  | neg p h => rw [eval, h]; rfl
  | conj p q h k | disj p q h k => rw [eval, h, k]; rfl

/-- Every formula remains in the middle on the same assignment. -/
theorem baseTS (Γ : Premises α) (p : Formula α) : ¬ TS free Γ p := by
  intro h
  have yes := h (fun _ => .gap) ⟨fun _ e => Bool.false_ne_true e.1, trivial⟩
    (fun r _ => by rw [all_middle]; rfl)
  rw [all_middle] at yes
  exact Bool.false_ne_true yes

namespace Switch

/-- The signal may vary. A separate symbol can represent a fixed undecided reading. -/
abbrev signal : Formula Bool := .atom true
abbrev pending : Formula Bool := .atom false
abbrev masked := signal.disj pending
abbrev empty : Premises Bool := fun _ => False

def fixed : Policy Bool := fun v => v false = .gap

def reading (b : Bool) : Bool → Evidence := fun i => if i then .ofBool b else .gap

theorem eligible (b : Bool) : allowed fixed (reading b) := by
  refine ⟨?_, rfl⟩
  intro i
  cases i <;> cases b <;> simp [Evidence.Consistent, reading, Evidence.gap, Evidence.ofBool]

/-- At this free valuation both local steps pass. Only the middle
statement changes standards when it becomes a premise. -/
theorem local_switch :
    allowed free (reading false) ∧ passes strict tolerant empty masked (reading false) ∧
    passes strict tolerant (add masked empty) signal (reading false) ∧
    ¬ passes strict tolerant empty signal (reading false) :=
  ⟨⟨(eligible false).1, trivial⟩,
    (local_failure ..).mpr ⟨fun _ h => h.elim, rfl, fun h => Bool.false_ne_true h.symm⟩⟩

/-- Fix the pending symbol at the middle. Both steps now pass globally.
The second premise can actually be strictly true when the signal is on.
K3 and LP standards block opposite steps of this attempted cut. -/
theorem masked_cut :
    ST fixed empty masked ∧ ST fixed (add masked empty) signal ∧
    ¬ ST fixed empty signal ∧
    (∃ v, allowed fixed v ∧ accepts strict (eval v masked)) ∧
    ¬ mixed strict strict fixed empty masked ∧
    ¬ mixed tolerant tolerant fixed (add masked empty) signal := by
  refine ⟨?_, ?_, ?_, ⟨reading true, eligible true, rfl⟩, ?_, ?_⟩
  · intro v a _
    have e : v false = .gap := a.2
    simp [accepts, eval, Evidence.disj, e, Evidence.gap]
  · intro v a h
    apply strict_to_tolerant a.1
    have val : Holds v masked := h masked (.inl rfl)
    have e : v false = .gap := a.2
    exact ((holds_disj ..).mp val).resolve_right (by simp [pending, e, Evidence.gap])
  · exact fun h => local_switch.2.2.2 (h _ (eligible false))
  · exact fun h => Bool.false_ne_true (h _ (eligible false) fun _ f => f.elim)
  · intro h
    apply Bool.false_ne_true
    exact (show (eval (reading false) signal).negative = false from
      h _ (eligible false) (by rintro _ (rfl | k); exact rfl; exact k.elim)).symm

/-- Knowing that the signal is bivalent restores projection of that
conjunct even though identity for the entire report still fails. -/
def reliable : Policy Bool := fun v => Bivalent (v true)
abbrev report := pending.conj signal
abbrev testimony : Premises Bool := fun p => p = report

theorem reliable_projection :
    TS reliable testimony signal ∧ ¬ TS reliable testimony report ∧
    (∃ v, allowed reliable v ∧ accepts tolerant (eval v report)) ∧
    ¬ TS reliable empty signal ∧ ¬ TS free testimony signal := by
  refine ⟨?_, ?_, ⟨reading true, ⟨(eligible true).1, rfl⟩, rfl⟩, ?_, baseTS _ _⟩
  · intro v a h
    have ok : (eval v report).negative = false := h report rfl
    have b : (v true).negative = !(v true).positive := a.2
    simp [eval, Evidence.conj, b] at ok
    exact ok.2
  · exact fun h => (identity_iff reliable report).mp h (reading true)
      ⟨(eligible true).1, rfl⟩ rfl
  · exact fun h => Bool.false_ne_true (h (reading false) ⟨(eligible false).1, rfl⟩
      fun _ f => f.elim)

/-- Use TS cut with the bivalent signal as the intermediate conclusion.
The disputed conjunction entails a disjunction but fails to entail itself. -/
theorem projection_cut :
    TS reliable testimony masked ∧ ¬ TS reliable testimony report := by
  refine ⟨ts_cut reliable_projection.1 ?_, reliable_projection.2.1⟩
  intro v a h
  have ok : (v true).negative = false := h signal (.inl rfl)
  have b : (v true).negative = !(v true).positive := a.2
  rw [b] at ok
  apply (holds_disj v signal pending).mpr
  exact .inl (by simpa [Holds, eval] using ok)

end Switch
end Philosophy.Logic.Studies.Tolerance
end
