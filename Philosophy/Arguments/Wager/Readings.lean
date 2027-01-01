module

public import Philosophy.Arguments.Wager.Reconstruction

/-!
# Pascal — The wager

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Wager

/-!
## Alternative premises

When does a positive chance of accepting the wager suffice if the draw also gives the agent
information?
-/

namespace Alternatives
open Reconstruction

abbrev P := Chance Rat
abbrev Tree (A : Type) := Lottery Rat A
variable {A : Type}

/-- A posterior and policy are functions of the observed signal alone.
    Randomization inside a signal cell uses the original independent draw. -/
def outcome (s : Stakes Rat) (t : Tree A) (p q : A → P) :=
  thenDraw (fun i => standard s (p i) (q i)) t

def pos (x : P) : Bool := decide (0 < x.val)
def zero (x : P) : Bool := decide (x.val = 0)

theorem support (s : Stakes Rat) (t : Tree A) (p q : A → P) :
    EU (outcome s t p q) = .gain ↔ reaches (fun i => pos (p i) && pos (q i)) t := by
  rw [gain_iff]
  have clean : ¬reaches losses (outcome s t p q) := by
    induction t with
    | sure i => simp [outcome, standard, play, bet, prior, thenDraw, conventional, reaches, losses]
    | split w _ _ ih jh =>
      simp only [outcome, thenDraw, reaches] at *
      grind
  rw [and_iff_left clean]
  induction t with
  | sure i =>
    simp [outcome, standard, play, bet, prior, thenDraw, conventional, reaches, gains, pos, and_comm]
  | split w _ _ ih jh =>
    simp only [outcome, thenDraw, reaches] at *
    grind

theorem some_acceptance (t : Tree A) (q : A → P) :
    0 < expect (fun i => (q i).val) t ↔ reaches (fun i => pos (q i)) t := by
  have nonneg (u : Tree A) : 0 ≤ expect (fun i => (q i).val) u := by
    induction u with
    | sure i => exact (q i).lower
    | split w _ _ ih jh => exact mix_nonneg w ih jh
  induction t with
  | sure i => simp [expect, reaches, pos]
  | split w l r ih jh =>
    rw [expect, mix_pos_iff w (nonneg l) (nonneg r), reaches]
    grind

theorem every_policy (s : Stakes Rat) (t : Tree A) (p : A → P) :
    (∀ q : A → P, 0 < expect (fun i => (q i).val) t → EU (outcome s t p q) = .gain) ↔
      ¬ reaches (fun i => zero (p i)) t := by
  simp only [some_acceptance, support]
  constructor
  · intro h hz
    let q : A → P := fun i => if zero (p i) then certain else never
    have same : (fun i => pos (q i)) = (fun i => zero (p i)) := by
      funext i
      simp only [q]
      split <;> simp_all only [pos, certain, never] <;> grind
    have bad := h q (by rw [same]; exact hz)
    suffices no : ∀ u : Tree A, ¬ reaches (fun i => pos (p i) && pos (q i)) u from no t bad
    intro u
    induction u with
    | sure i =>
      by_cases hi : (p i).val = 0 <;> simp [reaches, q, pos, zero, hi, never] <;> grind
    | split w _ _ ih jh => rw [reaches]; grind
  · intro clean q
    induction t with
    | sure i =>
      have bound := (p i).lower
      simp [reaches, pos, zero] at *
      grind
    | split w _ _ ih jh =>
      simp only [reaches] at *
      grind

def fair : Tree Bool := .split half (.sure true) (.sure false)
def follow (i : Bool) : P := if i then certain else never
def fresh (_ : Bool) : P := quarter
def favorable (i : Bool) : P := if i then half else never
def adverse (i : Bool) : P := if i then never else half

def observed (p : Bool → P) (g : Rat) :=
  expect (fun i => (p i).val) fair = 1 / 4 ∧
  expect (fun i => (follow i).val) fair = 1 / 2 ∧
  mass (outcome typical fair p follow) gains = g

def afterDraw (p : Bool → P) :=
  ∀ i : Bool, MaxEU pureMenu (score typical (p i)) (follow i)

theorem independent_control :
    observed fresh (1 / 8) ∧ EU (outcome typical fair fresh follow) = .gain ∧
    MaxEU fullMenu (score typical quarter) half ∧ ¬afterDraw fresh := by
  refine ⟨by simp [observed, outcome, mass, standard, play, prior, bet, thenDraw, conventional, gains, fair, expect, mix, fresh, follow, certain, never, half, quarter] <;> grind, ?_, coin_tie.2.1, ?_⟩
  · rw [support]
    simp [fair, reaches, pos, fresh, follow, certain, never, quarter, half] <;> grind
  · intro h
    have bad := (pure_wager typical quarter (by unfold quarter; grind)).2 never (h false)
    exact (by simp [never] : (never : P).val ≠ 1) bad

theorem informative_control :
    observed favorable (1 / 4) ∧ EU (outcome typical fair favorable follow) = .gain ∧
    afterDraw favorable ∧ observed adverse 0 ∧ EU (outcome typical fair adverse follow) ≠ .gain := by
  refine ⟨by simp [observed, outcome, mass, standard, play, prior, bet, thenDraw, conventional, gains, fair, expect, mix, follow, favorable, certain, never, half] <;> grind, ?_, ?_, by simp [observed, outcome, mass, standard, play, prior, bet, thenDraw, conventional, gains, fair, expect, mix, follow, adverse, certain, never, half] <;> grind, ?_⟩
  · rw [support]
    simp [fair, reaches, pos, favorable, follow, certain, never, half] <;> grind
  · intro i
    cases i
    · change MaxEU pureMenu (score typical never) never
      refine ⟨Or.inl rfl, ?_⟩
      intro b hb
      rw [zero_probability, zero_probability]
      change mix b typical.f₂ typical.f₃ ≤ mix never typical.f₂ typical.f₃
      have h := b.lower
      simp only [mix, never, typical]
      grind
    · exact (maximizing_iff typical half (by unfold half; grind) pureMenu
        ⟨certain, Or.inr rfl, by simp [certain] <;> grind⟩ certain).mpr ⟨Or.inr rfl, by simp [certain] <;> grind⟩
  · rw [Ne, support]
    simp [fair, reaches, pos, adverse, follow, certain, never, half] <;> grind

def residualChance : P := ⟨1 / 100, by grind, by grind⟩
def later (i : Bool) : P := if i then certain else residualChance

theorem residual_control :
    (∀ i, MaxEU fullMenu (score typical (fresh i)) (later i)) ∧
    expect (fun i => (later i).val) fair = 101 / 200 ∧
    EU (outcome typical fair fresh later) = .gain := by
  refine ⟨?_, by simp [expect, fair, mix, half, later, certain, residualChance] <;> grind, ?_⟩
  · intro i
    apply (maximizing_iff typical quarter (by unfold quarter; grind) fullMenu
      ⟨certain, True.intro, by simp [certain] <;> grind⟩ (later i)).mpr
    exact ⟨True.intro, by cases i <;> simp [later, certain, residualChance] <;> grind⟩
  · rw [support]
    simp [fair, reaches, pos, fresh, later, certain, residualChance, quarter, half] <;> grind

end Alternatives

/-!
## Boundary case

Can the stories of former doubters establish that practice is the only rational choice?
-/

namespace Boundary
open Reconstruction

-- Actual practice group, row in group, hypothetical choice, conversion.
abbrev Panel := Bool → Bool → Bool → Bool
def observed (x : Panel) (g i : Bool) := x g i g
def record (g i : Bool) := g && i
def harmless (x : Panel) := ∀ g i, x g i false = true → x g i true = true
def can (x : Panel) (a : Bool) := ∃ g i, x g i a = true

def people : Lottery Rat (Bool × Bool) :=
  .split half (.split half (.sure (true,true)) (.sure (true,false)))
              (.split half (.sure (false,true)) (.sure (false,false)))

def rate (x : Panel) (a : Bool) : Chance Rat :=
  let e := fun t : Bool × Bool => x t.1 t.2 a
  ⟨mass people e, (mass_bounds people e).1, (mass_bounds people e).2⟩

theorem positive (x : Panel) (a : Bool) : 0 < (rate x a).val ↔ can x a := by
  change 0 < mass people _ ↔ _
  rw [positive_iff_reaches]
  have left : 0 < half.val := by unfold half; grind
  have right : half.val < 1 := by unfold half; grind
  simp [people, reaches, left, right, can, Bool.exists_bool]
  <;> grind

def mandate (s : Stakes Rat) (p : Chance Rat) (r : Bool → Chance Rat) :=
  Required (fun _ => True) (fun a => score s p (r a)) (fun a => a = true)

theorem pure (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val)
    (r : Bool → Chance Rat) (pos : 0 < (r true).val) :
    mandate s p r ↔ ¬ 0 < (r false).val := by
  have opt (a : Bool) : MaxEU (fun _ => True) (fun i => score s p (r i)) a ↔
      0 < (r a).val := by
    rw [max_at_gain (v := fun i => score s p (r i))
      (fun i _ => standard_defined s p (r i))
      ⟨true, True.intro, (standard_gain s p _).mpr ⟨pos,hp⟩⟩, standard_gain]
    simp [hp]
  constructor
  · intro m h
    exact Bool.false_ne_true (m.2 false ((opt false).mpr h))
  · intro h
    refine ⟨⟨true, (opt true).mpr pos⟩, ?_⟩
    rintro (_|_) ok
    · exact False.elim (h ((opt false).mp ok))
    · rfl

def reportRate (g : Bool) : Chance Rat := if g then half else never

theorem naive (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val) :
    mandate s p reportRate := by
  rw [pure s p hp]
  · change ¬ (0 : Rat) < 0
    decide
  · change 0 < half.val
    unfold half
    grind

theorem hidden (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val)
    (x : Panel) (obs : ∀ g i, observed x g i = record g i) :
    mandate s p (rate x) ↔ ∀ i, x true i false = false := by
  have ha : can x true := ⟨true,true,obs true true⟩
  rw [pure s p hp _ ((positive x true).mpr ha), positive]
  constructor
  · intro no i
    cases h : x true i false
    · rfl
    · exact False.elim (no ⟨true,i,h⟩)
  · rintro clean ⟨g,i,h⟩
    have z : x g i false = false := by
      cases g
      · exact obs false i
      · exact clean i
    exact Bool.false_ne_true (z.symm.trans h)

def needed : Panel := fun g i a => g && i && a
def selection : Panel := fun g i _ => g && i
def both : Panel := fun g i a => i && (g || a)

theorem twins (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val) :
    (∀ g i, observed needed g i = record g i) ∧
    (∀ g i, observed selection g i = record g i) ∧
    harmless needed ∧ harmless selection ∧
    (∀ g i, selection g i true = selection g i false) ∧
    mandate s p (rate needed) ∧ ¬ mandate s p (rate selection) := by
  have n : ∀ g i, observed needed g i = record g i := by decide
  have u : ∀ g i, observed selection g i = record g i := by decide
  rw [hidden s p hp needed n, hidden s p hp selection u]
  unfold harmless
  decide

theorem helps_but_ties (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val) :
    (∀ g i, observed both g i = record g i) ∧ harmless both ∧
    (rate both false).val < (rate both true).val ∧
    (∀ a, score s p (rate both a) = .gain) ∧ ¬mandate s p (rate both) := by
  have o : ∀ g i, observed both g i = record g i := by decide
  refine ⟨o, ?_, ?_, ?_, ?_⟩
  · unfold harmless
    decide
  · simp [rate, people, both, mass, expect, mix, half]
    <;> grind
  · intro a
    exact (standard_gain s p _).mpr ⟨(positive both a).mpr ⟨true,true,rfl⟩,hp⟩
  · rw [hidden s p hp both o]
    decide

-- Cases with only practitioner testimony need not agree on abstainer outcomes.
def extra : Panel := fun _ i _ => i

theorem fewer_reports :
    (∀ i, observed needed true i = observed extra true i) ∧
    observed needed false true ≠ observed extra false true ∧
    harmless extra ∧ can extra false ∧ ¬can needed false := by
  unfold harmless can
  decide

def qualifies (x : Panel) (gift : Bool → Bool → Bool) : Panel :=
  fun g i a => x g i a && gift g i

def onFirst (g i : Bool) := g && i
def onOther (g i : Bool) := g && !i

theorem inspiration (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val) :
    mass people (fun t => onFirst t.1 t.2) = 1 / 4 ∧
    mass people (fun t => onOther t.1 t.2) = 1 / 4 ∧
    mandate s p (rate (qualifies needed onFirst)) ∧
    (∀ a, score s p (rate (qualifies needed onOther) a) = .cash (mix p s.f₁ s.f₃)) ∧
    ¬mandate s p (rate (qualifies needed onOther)) := by
  have same (a : Bool) : rate (qualifies needed onOther) a = never := by
    have ext (u v : Chance Rat) (h : u.val = v.val) : u = v := by
      cases u
      cases v
      cases h
      rfl
    apply ext
    cases a <;> simp [rate, people, qualifies, needed, onOther, mass, expect, mix, never]
    <;> grind
  have val (a : Bool) : score s p (rate (qualifies needed onOther) a) = .cash (mix p s.f₁ s.f₃) := by
    rw [same]
    exact (outright s p hp).2
  refine ⟨?_, ?_, ?_, val, ?_⟩
  · simp [mass, people, expect, mix, half, onFirst]
    <;> grind
  · simp [mass, people, expect, mix, half, onOther]
    <;> grind
  · rw [hidden s p hp _ (by decide)]
    decide
  · intro m
    apply Bool.false_ne_true
    apply m.2 false
    refine ⟨True.intro, fun a _ => ?_⟩
    dsimp only
    rw [val false, val a]
    exact Std.le_refl _

def policy (s : Stakes Rat) (p : Chance Rat) (x : Panel) (q : Chance Rat) :=
  EU (.split q (standard s p (rate x true)) (standard s p (rate x false)))

theorem coin (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val)
    (x : Panel) (h : can x true) (q : Chance Rat) (hq : 0 < q.val) :
    MaxEU fullMenu (policy s p x) q ∧ policy s p x q = .gain := by
  have gain : policy s p x q = .gain := by
    rw [policy, reduce_cultivation, standard_gain]
    refine ⟨?_, hp⟩
    change 0 < mix q _ _
    rw [mix_pos_iff q (rate x true).lower (rate x false).lower]
    exact Or.inl ⟨hq,(positive x true).mpr h⟩
  have ok (r : Chance Rat) (_ : fullMenu r) : policy s p x r ≠ .undefined := by
    rw [policy, reduce_cultivation]
    exact standard_defined _ _ _
  rw [max_at_gain ok ⟨q, True.intro, gain⟩]
  exact ⟨⟨True.intro,gain⟩,gain⟩

theorem frequencies (x : Panel) (obs : ∀ g i, observed x g i = record g i) (g : Bool) :
    mass (.split half (.sure true) (.sure false)) (observed x g) = (reportRate g).val := by
  cases g <;> simp [mass, expect, mix, obs, record, reportRate, half, never]
  <;> grind

theorem rates :
    (rate needed true).val = 1 / 4 ∧ (rate needed false).val = 0 ∧
    (rate selection true).val = 1 / 4 ∧ (rate selection false).val = 1 / 4 ∧
    (rate both true).val = 1 / 2 ∧ (rate both false).val = 1 / 4 := by
  simp [rate, people, needed, selection, both, mass, expect, mix, half]
  <;> grind

theorem menu (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val) :
    mandate s p (rate needed) ∧
    MaxEU fullMenu (policy s p needed) half ∧
    ¬Required fullMenu (policy s p needed) (fun q => q.val = 1) := by
  have pos : 0 < half.val := by unfold half; grind
  have opt := (coin s p hp needed ⟨true,true,rfl⟩ half pos).1
  have lt : half.val < 1 := by unfold half; grind
  exact ⟨(twins s p hp).2.2.2.2.2.1, opt, fun m => (Lean.Grind.Preorder.ne_of_lt lt) (m.2 half opt)⟩

-- The gift misses the sole believer. Give practice a unit earthly return.
def earthly (a : Bool) : Stakes Rat := if a then ⟨1,1,1⟩ else ⟨0,0,0⟩

def benefit (p : Chance Rat) (a : Bool) :=
  score (earthly a) p (rate (qualifies needed onOther) a)

theorem finite_return (p : Chance Rat) (hp : 0 < p.val) :
    benefit p true = .cash 1 ∧ benefit p false = .cash 0 ∧
    Required (fun _ => True) (benefit p) (fun a => a = true) := by
  have yes : benefit p true = .cash 1 := by
    rw [benefit, (inspiration (earthly true) p hp).2.2.2.1 true]
    exact congrArg Value.cash (mix_const p 1)
  have no : benefit p false = .cash 0 := by
    rw [benefit, (inspiration (earthly false) p hp).2.2.2.1 false]
    exact congrArg Value.cash (mix_const p 0)
  refine ⟨yes,no,⟨true,True.intro,?_⟩,?_⟩
  · intro a _
    cases a
    · rw [yes,no]
      exact (by decide : (0 : Rat) ≤ 1)
    · rw [yes]
      exact (by decide : (1 : Rat) ≤ 1)
  · intro a opt
    cases a
    · have h := opt.2 true True.intro
      rw [no,yes] at h
      exact False.elim ((by decide : ¬ (1 : Rat) ≤ 0) h)
    · rfl

end Boundary

/-!
## Related arguments

Does a threshold comparison restore Pascal’s demand for full commitment without abandoning the
finite wager that motivates it?
-/

namespace Exchange

open Reconstruction Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [DecidableLT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def larger (x y : R) := if x < y then y else x

def above (x : R) : Prize R → Bool
  | .cash y => decide (x < y)
  | .gain => true
  | .loss => false

def tail (s : Stakes R) (p q : Chance R) (x : R) :=
  mass (standard s p q) (above x)

def refuse (s : Stakes R) (p : Chance R) (x : R) :=
  mix p (if x < s.f₁ then 1 else 0) (if x < s.f₃ then 1 else 0)

def take (s : Stakes R) (p : Chance R) (x : R) :=
  mix p 1 (if x < s.f₂ then 1 else 0)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem lottery (s : Stakes R) (p q : Chance R) (x : R) :
    tail s p q x = mix q (take s p x) (refuse s p x) := by
  simp [tail,standard,play,thenDraw,prior,bet,mass,expect,conventional,above,take,refuse]

def Covers (s : Stakes R) (p : Chance R) := refuse s p s.f₂ ≤ p.val

theorem benchmark (s : Stakes R) (p : Chance R) :
    (∀ x, refuse s p x ≤ take s p x) ↔ Covers s p := by
  have lo := p.lower
  have hi := p.upper
  constructor
  · intro h
    have eq : take s p s.f₂ = p.val := by unfold take mix; grind
    unfold Covers
    exact eq ▸ h s.f₂
  · intro bound x
    unfold Covers refuse mix at bound
    unfold take refuse mix
    split <;> split <;> split <;> split at bound <;> split at bound <;> grind

def Beats (s : Stakes R) (p b q : Chance R) :=
  (∀ x, tail s p q x ≤ tail s p b x) ∧ ∃ x, tail s p q x < tail s p b x

theorem high (s : Stakes R) (p q : Chance R) :
    tail s p q (larger s.f₁ (larger s.f₂ s.f₃)) = q.val*p.val := by
  rw [lottery]
  unfold take refuse mix larger
  grind

theorem rank (s : Stakes R) (p : Chance R) (hp : 0 < p.val) (b q : Chance R) :
    Beats s p b q ↔ q.val < b.val ∧ Covers s p := by
  constructor
  · rintro ⟨all,x,lt⟩
    have hi := all (larger s.f₁ (larger s.f₂ s.f₃))
    rw [high,high] at hi
    have le := (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp hi
    have gt : q.val < b.val := by
      rw [lottery,lottery] at lt
      unfold mix at lt
      rcases PartialOrder.le_iff_lt_or_eq.mp le with h | eq
      · exact h
      · rw [eq] at lt
        exact False.elim (Preorder.lt_irrefl _ lt)
    refine ⟨gt,(benchmark s p).mp ?_⟩
    intro y
    have weak := all y
    rw [lottery,lottery] at weak
    unfold mix at weak
    apply LinearOrder.le_of_not_lt
    intro less
    have pos := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr gt) (OrderedAdd.sub_pos_iff.mpr less)
    grind
  · rintro ⟨gt,cover⟩
    refine ⟨?_,larger s.f₁ (larger s.f₂ s.f₃),?_⟩
    · intro x
      have le := (benchmark s p).mpr cover x
      have pos := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr (le_of_lt gt)) (OrderedAdd.sub_nonneg_iff.mpr le)
      rw [lottery,lottery]
      unfold mix
      grind
    · rw [high,high]
      exact OrderedRing.mul_lt_mul_of_pos_right gt hp

def Allowed (s : Stakes R) (p q : Chance R) := ¬ ∃ b, Beats s p b q

theorem permission (s : Stakes R) (p : Chance R) (hp : 0 < p.val) (q : Chance R) :
    Allowed s p q ↔ q.val = 1 ∨ ¬ Covers s p := by
  constructor
  · intro h
    rcases PartialOrder.le_iff_lt_or_eq.mp q.upper with lt | eq
    · exact Or.inr (fun c => h ⟨certain,(rank _ _ hp _ _).mpr ⟨lt,c⟩⟩)
    · exact Or.inl eq
  · rintro h ⟨b,hb⟩
    obtain ⟨gt,c⟩ := (rank _ _ hp _ _).mp hb
    have bound := b.upper
    grind

theorem objection (s : Stakes R) (p : Chance R) (hp : 0 < p.val) (q : Chance R)
    (pos : 0 < q.val) (lt : q.val < 1) :
    MaxEU fullMenu (score s p) q ∧
    (Allowed s p q ↔ p.val < refuse s p s.f₂) := by
  refine ⟨(mixed_objection s p hp q pos lt).2.1,?_⟩
  rw [permission s p hp]
  unfold Covers
  grind

def small : Chance Rat := ⟨1/100,by decide +kernel,by decide +kernel⟩
def tenth : Chance Rat := ⟨1/10,by decide +kernel,by decide +kernel⟩
def costly : Stakes Rat := ⟨10,9,10⟩
def costless : Stakes Rat := ⟨10,10,10⟩

theorem first :
    Allowed costly small never ∧ Allowed costly small certain ∧
    Required pureMenu (score costly small) (fun q => q.val = 1) := by
  rw [permission costly small (by decide +kernel),permission costly small (by decide +kernel)]
  exact ⟨Or.inr (by unfold Covers; decide +kernel),Or.inl rfl,pure_wager _ _ (by decide +kernel)⟩

theorem second :
    Beats costless small certain never ∧
    Required pureMenu (score costless small) (fun q => q.val = 1) := by
  exact ⟨(rank _ _ (by decide +kernel) _ _).mpr ⟨by decide +kernel,by unfold Covers; decide +kernel⟩,
    pure_wager _ _ (by decide +kernel)⟩

theorem third :
    mass (standard costless tenth tenth) gains = small.val ∧
    mass (standard costless tenth certain) gains = tenth.val ∧
    score costless tenth tenth = score costless tenth certain ∧
    Beats costless tenth certain tenth ∧ ¬ Allowed costless tenth tenth := by
  have d : Beats costless tenth certain tenth :=
    (rank _ _ (by decide +kernel) _ _).mpr ⟨by decide +kernel,by unfold Covers; decide +kernel⟩
  exact ⟨by decide +kernel,by decide +kernel,(mixed_objection _ _ (by decide +kernel) _ (by decide +kernel) (by decide +kernel)).1,
    d,fun h => h ⟨certain,d⟩⟩

-- Declining under God brings less than in the common-floor examples.
theorem changed :
    Beats typical half certain half ∧
    Allowed typical quarter half ∧
    MaxEU fullMenu (score typical half) half ∧
    MaxEU fullMenu (score typical quarter) half := by
  rw [rank _ _ (by decide +kernel),permission _ _ (by decide +kernel)]
  exact ⟨⟨by decide +kernel, by unfold Covers; decide +kernel⟩,Or.inr (by unfold Covers; decide +kernel),
    (mixed_objection _ _ (by decide +kernel) _ (by decide +kernel) (by decide +kernel)).2.1,
    (mixed_objection _ _ (by decide +kernel) _ (by decide +kernel) (by decide +kernel)).2.1⟩

theorem threshold (s : Stakes R) (p : Chance R) (cost : s.f₂ < s.f₃) (low : s.f₁ ≤ s.f₂) :
    Covers s p ↔ 1 - p.val ≤ p.val := by
  unfold Covers refuse mix
  split <;> grind

theorem earthly (s : Stakes R) (p : Chance R) (hp : 0 < p.val) (gain : s.f₃ ≤ s.f₂)
    (q : Chance R) :
    Allowed s p q ↔ q.val = 1 := by
  have h : Covers s p := by
    have lo := p.lower
    unfold Covers refuse mix
    split <;> split <;> grind
  rw [permission s p hp,or_iff_left (fun a => a h)]

def playLives (r : Rat) : Lottery Rat (Prize Rat) :=
  .split half (.sure (.cash r)) (.sure (.cash 0))

def safe : Lottery Rat (Prize Rat) := .sure (.cash 1)

theorem finite_lives :
    expect residual (playLives 2) = expect residual safe ∧
    expect residual safe < expect residual (playLives 3) ∧
    mass (playLives 2) (above 0) < mass safe (above 0) ∧
    mass (playLives 3) (above 0) < mass safe (above 0) ∧
    mass safe (above 1) < mass (playLives 2) (above 1) ∧
    mass safe (above 1) < mass (playLives 3) (above 1) := by decide +kernel

-- A positive mean benefit in the absence of God can still leave a loss.
def uncertain (p : Chance Rat) : Lottery Rat (Prize Rat) :=
  .split p (.sure .gain) (.split half (.sure (.cash 9)) (.sure (.cash 13)))

theorem mean_gain :
    10 < mix half 9 13 ∧
    mass (uncertain small) (above 9) < mass (standard costless small never) (above 9) ∧
    mass (standard costless small never) (above 10) < mass (uncertain small) (above 10) ∧
    mass (uncertain small) gains = mass (standard costless small certain) gains := by
  decide +kernel

end Exchange

end Philosophy.Arguments.Wager
end
