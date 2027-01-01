module

public import Std

/-!
# Van Inwagen — The consequence argument

If no one can guarantee a different past or guarantee different laws, can someone still
guarantee a different outcome?
-/

@[expose] public section
namespace Philosophy.Arguments.ConsequenceArgument

/-!
The consequence argument. This file is independent of the first-pass proofs.

W ranges over complete possibilities and I over individual opportunities
(agent and time). A proposition is identified with its truth set. Sections
1–4 use metaphysical necessity over W. The last section models List's
history-relative modalities separately.
-/

namespace Reconstruction
abbrev Region (W : Type) := W → Prop
abbrev Operator (W : Type) := Region W → Prop
variable {W I : Type}
def Sub (p q : Region W) : Prop := ∀ w, p w → q w
def neg (p : Region W) : Region W := fun w => ¬p w
def both (p q : Region W) : Region W := fun w => p w ∧ q w
def either (p q : Region W) : Region W := fun w => p w ∨ q w
def implies (p q : Region W) : Region W := fun w => p w → q w
def point (v : W) : Region W := fun w => w = v
def Box (p : Region W) : Prop := ∀ w, p w

/-! ## 1. Van Inwagen's seven lines, before choosing an interpretation of N -/

def Alpha (n : Operator W) : Prop := ∀ p, Box p → n p
def Beta (n : Operator W) : Prop := ∀ p q, n p → n (implies p q) → n q
def Closure (n : Operator W) : Prop := ∀ p q, n p → Box (implies p q) → n q
def Agglomeration (n : Operator W) : Prop := ∀ p q, n p → n q → n (both p q)
def Determines (past laws p : Region W) : Prop := Box (implies (both past laws) p)
def DeterminismAt (w : W) (past laws : Region W) : Prop :=
  ∀ p : Region W, p w → Determines past laws p

theorem exportation (past laws p : Region W) (h : Determines past laws p) :
    Box (implies past (implies laws p)) :=
  fun w hp hl => h w ⟨hp, hl⟩

theorem seven_lines {n : Operator W} (a : Alpha n) (b : Beta n)
    (past laws p : Region W) (line1 : Determines past laws p)
    (line4 : n past) (line6 : n laws) : n p := by
  have line2 := exportation past laws p line1
  have line3 := a _ line2
  have line5 := b past (implies laws p) line4 line3
  exact b laws p line6 line5

-- With all predicates available, single-history determination is exactly
-- uniqueness of the world matching this past and this law proposition.
theorem determinism_iff_unique (w : W) (past laws : Region W) :
    DeterminismAt w past laws ↔ ∀ v, past v → laws v → v = w := by
  constructor
  · intro h v hp hl
    exact h (point w) rfl v ⟨hp, hl⟩
  · intro h p hw v hv
    rw [h v hv.1 hv.2]
    exact hw

theorem closure_from_rules {n : Operator W} (a : Alpha n) (b : Beta n) :
    Closure n := fun p q hp h => b p q hp (a _ h)

theorem agglomerate_from_rules {n : Operator W} (a : Alpha n) (b : Beta n) :
    Agglomeration n := by
  intro p q hp hq
  exact seven_lines a b p q (both p q) (fun _ h => h) hp hq

theorem beta_from_closure_and_agglomeration {n : Operator W}
    (c : Closure n) (g : Agglomeration n) : Beta n := by
  intro p q hp hpq
  exact c _ _ (g _ _ hp hpq) (fun _ h => h.2 h.1)

-- Even in models where Beta fails, Closure suffices to obtain line 5.
theorem first_transfer {n : Operator W} (c : Closure n) (past laws p : Region W)
    (h : Determines past laws p) (hp : n past) : n (implies laws p) :=
  c _ _ hp (exportation past laws p h)

-- The shorter argument changes the premise to fixedness of the conjunction.
theorem joint_transfer {n : Operator W} (c : Closure n) (past laws p : Region W)
    (h : Determines past laws p) (hpl : n (both past laws)) : n p :=
  c _ _ hpl h

-- This is a propositional schema. It does not single out genuine laws or pasts.
def TransferSchema (n : Operator W) : Prop :=
  ∀ past laws p, Determines past laws p → n past → n laws → n p

theorem schema_iff_beta {n : Operator W} (a : Alpha n) :
    TransferSchema n ↔ Beta n := by
  constructor
  · intro s p q hp hi
    exact s p (implies p q) q (fun _ t => t.2 t.1) hp hi
  · exact fun b => seven_lines a b

/-! ## 2. Access to regions, van Inwagen (2000), pp. 4–10 -/

structure Frame (W I : Type) where
  actual : W
  slot : I
  access : I → Region W → Prop
  here : ∀ i p, p actual → access i p
  larger : ∀ i p q, access i p → Sub p q → access i q
  possible : ∀ i p, access i p → ∃ v, p v

namespace Frame
variable (f : Frame W I)
def Can (p : Region W) : Prop := ∃ i, f.access i p
def Exact (i : I) (r : Region W) : Prop :=
  f.access i r ∧ ∀ s, f.access i s → Sub s r → Sub r s
def Covered : Prop :=
  ∀ i r, f.access i r → ∃ s, f.Exact i s ∧ Sub s r

-- First reading, truth and overlap with every accessible region.
def Original (p : Region W) : Prop :=
  p f.actual ∧ ∀ i r, f.access i r → ∃ v, r v ∧ p v
-- Revised reading, containment of every region of exact access.
def Revised (p : Region W) : Prop :=
  p f.actual ∧ ∀ i r, f.Exact i r → Sub r p

theorem original_iff_no_escape (p : Region W) :
    f.Original p ↔ ¬f.Can (neg p) := by
  constructor
  · rintro h ⟨i, hi⟩
    obtain ⟨_, hn, hp⟩ := h.2 i _ hi
    exact hn hp
  · intro hn
    constructor
    · exact Classical.byContradiction fun h => hn ⟨f.slot, f.here _ _ h⟩
    · intro i r hr
      apply Classical.byContradiction
      intro h
      exact hn ⟨i, f.larger i r _ hr (fun v hv hp => h ⟨v, hv, hp⟩)⟩

theorem original_alpha : Alpha f.Original := by
  intro p h
  refine ⟨h _, ?_⟩
  intro i r hr
  obtain ⟨v, hv⟩ := f.possible i r hr
  exact ⟨v, hv, h v⟩

theorem original_closure : Closure f.Original := by
  intro p q hp h
  refine ⟨h _ hp.1, ?_⟩
  intro i r hr
  obtain ⟨v, hv, hpv⟩ := hp.2 i r hr
  exact ⟨v, hv, h v hpv⟩

theorem revised_alpha : Alpha f.Revised :=
  fun _ h => ⟨h _, fun _ _ _ v _ => h v⟩

theorem revised_beta : Beta f.Revised := by
  intro p q hp hi
  exact ⟨hi.1 hp.1, fun i r h v hv => hi.2 i r h v hv (hp.2 i r h v hv)⟩

theorem revised_argument : TransferSchema f.Revised :=
  (schema_iff_beta f.revised_alpha).mpr f.revised_beta

theorem revised_to_original (base : f.Covered) (p : Region W) (h : f.Revised p) :
    f.Original p := by
  refine ⟨h.1, ?_⟩
  intro i r hr
  obtain ⟨s, hs, sub⟩ := base i r hr
  obtain ⟨v, hv⟩ := f.possible i _ hs.1
  exact ⟨v, sub _ hv, h.2 i _ hs v hv⟩

-- Incompatibility is conditional on the link between freedom and choice.
-- Do not silently identify the revised operator with the original one.
theorem no_free_true_proposition (base : f.Covered)
    (past laws : Region W) (det : DeterminismAt f.actual past laws)
    (hp : f.Revised past) (hl : f.Revised laws)
    (Free : Region W → Prop)
    (bridge : ∀ p, Free p → p f.actual ∧ ¬ f.Original p) :
    ¬ ∃ p, Free p := by
  rintro ⟨p, hfree⟩
  obtain ⟨ht, hchoice⟩ := bridge p hfree
  exact hchoice (f.revised_to_original base p (f.revised_argument _ _ _ (det p ht) hp hl))

/-! ## 3. Characterizations and limits of the repair -/

-- A union someone can ensure has at least one disjunct someone can ensure.
-- Different slots may witness the antecedent and the consequent.
def Prime : Prop :=
  ∀ p q, f.Can (either p q) → f.Can p ∨ f.Can q

theorem original_beta_iff_agglomeration :
    Beta f.Original ↔ Agglomeration f.Original :=
  ⟨agglomerate_from_rules f.original_alpha,
   beta_from_closure_and_agglomeration f.original_closure⟩

theorem original_beta_iff_prime : Beta f.Original ↔ f.Prime := by
  rw [f.original_beta_iff_agglomeration]
  constructor
  · intro g p q h
    apply Classical.byContradiction
    intro hn
    have avoid (r : Region W) (hno : ¬ f.Can r) : f.Original (neg r) := by
      apply (f.original_iff_no_escape _).mpr
      rintro ⟨i, hi⟩
      exact hno ⟨i, f.larger i _ _ hi (fun _ hnn => Classical.byContradiction hnn)⟩
    have hu := g _ _ (avoid p (fun hp => hn (.inl hp))) (avoid q (fun hq => hn (.inr hq)))
    obtain ⟨i, hi⟩ := h
    obtain ⟨_, hv, hnp, hnq⟩ := hu.2 i _ hi
    exact Or.elim hv hnp hnq
  · intro prime p q hp hq
    apply (f.original_iff_no_escape _).mpr
    rintro ⟨i, hi⟩
    have h : f.Can (either (neg p) (neg q)) := by
      refine ⟨i, f.larger i _ _ hi ?_⟩
      intro v hv
      by_cases h' : p v
      · exact .inr (fun hqv => hv ⟨h', hqv⟩)
      · exact .inl h'
    exact Or.elim (prime _ _ h)
      ((f.original_iff_no_escape _).mp hp) ((f.original_iff_no_escape _).mp hq)

-- Refine an accessible region by considering one potentially removable
-- world at a time. The remainder of the domain can be arbitrary.
theorem refine_region (i : I) (xs : List W) :
    ∀ r, f.access i r →
      (∀ s, f.access i s → Sub s r → ∀ v, r v → ¬s v → v ∈ xs) →
      ∃ t, f.Exact i t ∧ Sub t r := by
  induction xs with
  | nil =>
    intro r hr bound
    refine ⟨r, ⟨hr, ?_⟩, fun _ h => h⟩
    intro s hs sub v hv
    apply Classical.byContradiction
    intro hn
    exact List.not_mem_nil (bound s hs sub v hv hn)
  | cons x xs ih =>
    intro r hr bound
    by_cases cut : ∃ s, f.access i s ∧ Sub s r ∧ ¬s x
    · obtain ⟨s, hs, sub, nx⟩ := cut
      have next : ∀ t, f.access i t → Sub t s → ∀ v, s v → ¬t v → v ∈ xs := by
        intro t ht sub' v hv nt
        have mem := bound t ht (fun w hw => sub w (sub' w hw)) v (sub v hv) nt
        rcases List.mem_cons.mp mem with e | h
        · exact False.elim (nx (e ▸ hv))
        · exact h
      obtain ⟨t, he, sub'⟩ := ih s hs next
      exact ⟨t, he, fun w hw => sub w (sub' w hw)⟩
    · apply ih r hr
      intro s hs sub v hv ns
      rcases List.mem_cons.mp (bound s hs sub v hv ns) with e | h
      · exact False.elim (cut ⟨s, hs, sub, e ▸ ns⟩)
      · exact h

theorem covered_of_finite (xs : List W) (all : ∀ v, v ∈ xs) : f.Covered :=
  fun i r hr => f.refine_region i xs r hr (fun _ _ _ v _ _ => all v)

def ExactPoints : Prop := ∀ i r, f.Exact i r → ∀ x y, r x → r y → x = y

theorem original_to_revised_of_points (pts : f.ExactPoints) (p : Region W)
    (h : f.Original p) : f.Revised p := by
  refine ⟨h.1, ?_⟩
  intro i r hr v hv
  obtain ⟨u, hu, hpu⟩ := h.2 i _ hr.1
  rw [pts i r hr v u hv hu]
  exact hpu

theorem beta_of_exact_points (base : f.Covered) (pts : f.ExactPoints) :
    Beta f.Original := by
  intro p q hp hi
  exact f.revised_to_original base q (f.revised_beta p q
    (f.original_to_revised_of_points pts _ hp) (f.original_to_revised_of_points pts _ hi))

-- The converse needs a *single* slot. Minimality is opportunity-relative.
theorem single_slot_beta_iff_points (g : Frame W Unit) (base : g.Covered) :
    Beta g.Original ↔ g.ExactPoints := by
  refine ⟨?_, g.beta_of_exact_points base⟩
  intro b i r hr x y hx hy
  have split : g.Can (either (point y) (fun z => r z ∧ z ≠ y)) := by
    refine ⟨i, g.larger i _ _ hr.1 ?_⟩
    intro v hv
    by_cases h : v = y
    · exact .inl h
    · exact .inr ⟨hv, h⟩
  rcases (g.original_beta_iff_prime.mp b) _ _ split with left | right
  · obtain ⟨_, hl⟩ := left
    exact hr.2 _ hl (fun z hz => (show z = y from hz).symm ▸ hy) x hx
  · obtain ⟨_, hr'⟩ := right
    exact False.elim ((hr.2 _ hr' (fun _ h => h.1) y hy).2 rfl)

end Frame

/-! ## 4. Checked models: the coin, the two premises, and the repair -/

-- One may leave things as they are or take one action with two possible
-- outcomes. Access is precisely the upward closure of the two generators.
def fork (a x y : W) : Frame W Unit where
  actual := a
  slot := ()
  access := fun _ r => r a ∨ (r x ∧ r y)
  here := fun _ _ h => .inl h
  larger := by
    intro _ _ _ h sub
    exact Or.elim h (fun ha => .inl (sub _ ha))
      (fun hxy => .inr ⟨sub _ hxy.1, sub _ hxy.2⟩)
  possible := fun _ _ h => Or.elim h (fun ha => ⟨a, ha⟩) (fun hxy => ⟨x, hxy.1⟩)

def pair (x y : W) : Region W := either (point x) (point y)

theorem fork_original (a x y : W) (p : Region W) :
    (fork a x y).Original p ↔ p a ∧ (p x ∨ p y) := by
  constructor
  · intro h
    obtain ⟨v, hv, hp⟩ := h.2 () (pair x y) (.inr ⟨.inl rfl, .inr rfl⟩)
    refine ⟨h.1, ?_⟩
    rcases hv with vx | vy
    · exact .inl ((show v = x from vx) ▸ hp)
    · exact .inr ((show v = y from vy) ▸ hp)
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro _ _ hr
    rcases hr with hra | ⟨hrx, hry⟩
    · exact ⟨a, hra, ha⟩
    · exact Or.elim h (fun hx => ⟨x, hrx, hx⟩) (fun hy => ⟨y, hry, hy⟩)

theorem fork_exact_pair {a x y : W} (ax : a ≠ x) (ay : a ≠ y) :
    (fork a x y).Exact () (pair x y) := by
  refine ⟨.inr ⟨.inl rfl, .inr rfl⟩, ?_⟩
  intro s hs sub v hv
  rcases hs with ha | ⟨hx, hy⟩
  · exact False.elim (Or.elim (sub a ha) ax ay)
  · rcases hv with vx | vy
    · exact (show v = x from vx).symm ▸ hx
    · exact (show v = y from vy).symm ▸ hy

theorem fork_revised {a x y : W} (ax : a ≠ x) (ay : a ≠ y) (p : Region W) :
    (fork a x y).Revised p ↔ p a ∧ p x ∧ p y := by
  constructor
  · intro h
    have s := h.2 _ _ (fork_exact_pair ax ay)
    exact ⟨h.1, s _ (.inl rfl), s _ (.inr rfl)⟩
  · rintro ⟨ha, hx, hy⟩
    refine ⟨ha, ?_⟩
    intro i r hr v hv
    rcases hr.1 with hra | ⟨hrx, hry⟩
    · have e : v = a := hr.2 (point a) (.inl rfl)
        (fun z hz => (show z = a from hz).symm ▸ hra) v hv
      exact e.symm ▸ ha
    · have sub : Sub (pair x y) r := by
        intro z hz
        rcases hz with zx | zy
        · exact (show z = x from zx).symm ▸ hrx
        · exact (show z = y from zy).symm ▸ hry
      rcases hr.2 _ (.inr ⟨.inl rfl, .inr rfl⟩) sub v hv with vx | vy
      · exact (show v = x from vx).symm ▸ hx
      · exact (show v = y from vy).symm ▸ hy

namespace Coin
inductive Outcome where
  | idle | heads | tails
  deriving DecidableEq

open Outcome
def model := fork idle heads tails
def noHeads : Region Outcome := fun w => w ≠ heads
def noTails : Region Outcome := fun w => w ≠ tails
def untossed := both noHeads noTails

theorem opportunity : model.Can (neg untossed) :=
  ⟨(), .inr ⟨fun h => h.1 rfl, fun h => h.2 rfl⟩⟩

theorem mckay_johnson :
    model.Original noHeads ∧ model.Original noTails ∧ ¬ model.Original untossed := by
  refine ⟨(fork_original _ _ _ _).mpr ⟨by unfold noHeads; decide, .inr (by unfold noHeads; decide)⟩,
    (fork_original _ _ _ _).mpr ⟨by unfold noTails; decide, .inl (by unfold noTails; decide)⟩, ?_⟩
  exact fun h => ((model.original_iff_no_escape _).mp h) opportunity

-- This is a separate substitution for Beta itself. The second premise
-- now concerns a material conditional, not simply the second conjunct.
theorem direct_beta_failure :
    model.Original noHeads ∧ model.Original (implies noHeads untossed) ∧
    ¬ model.Original untossed := by
  refine ⟨mckay_johnson.1, ?_, mckay_johnson.2.2⟩
  exact first_transfer model.original_closure noTails noHeads untossed
    (fun _ h => ⟨h.2, h.1⟩) mckay_johnson.2.1

theorem rules : Alpha model.Original ∧ Closure model.Original ∧
    ¬ Agglomeration model.Original ∧ ¬ Beta model.Original := by
  refine ⟨model.original_alpha, model.original_closure, ?_, ?_⟩
  · exact fun g => mckay_johnson.2.2 (g _ _ mckay_johnson.1 mckay_johnson.2.1)
  · exact fun b => direct_beta_failure.2.2 (b _ _ direct_beta_failure.1 direct_beta_failure.2.1)

theorem revision_cost :
    model.Covered ∧ Beta model.Revised ∧ ¬ model.Revised noHeads ∧ ¬ model.Revised noTails := by
  refine ⟨model.covered_of_finite [idle, heads, tails] (by intro v; cases v <;> simp),
    model.revised_beta, ?_, ?_⟩
  · intro h
    exact h.2 () _ (fork_exact_pair (by decide : idle ≠ heads) (by decide : idle ≠ tails))
      heads (.inl rfl) rfl
  · intro h
    exact h.2 () _ (fork_exact_pair (by decide : idle ≠ heads) (by decide : idle ≠ tails))
      tails (.inr rfl) rfl

-- Sensitivity to replacing the set of outcomes by one selected outcome.
-- For each selection Beta holds, but one of the two old premises is lost.
theorem resolved (z : Outcome) (hz : z = heads ∨ z = tails) :
    Beta (fork idle z z).Original ∧
    ¬ ((fork idle z z).Original noHeads ∧ (fork idle z z).Original noTails) := by
  constructor
  · intro p q hp hi
    obtain ⟨pa, pz⟩ := (fork_original _ _ _ _).mp hp
    obtain ⟨ia, iz⟩ := (fork_original _ _ _ _).mp hi
    exact (fork_original _ _ _ _).mpr
      ⟨ia pa, .inl ((Or.elim iz id id) (Or.elim pz id id))⟩
  · rintro ⟨h1, h2⟩
    rcases hz with e | e
    · exact (Or.elim ((fork_original _ _ _ _).mp h1).2 id id) e
    · exact (Or.elim ((fork_original _ _ _ _).mp h2).2 id id) e

-- Two different opportunities. Pooling access before taking minima can
-- erase an exact region. Beta still holds for the original operator here.
def twoSlots : Frame Outcome Bool where
  actual := idle
  slot := false
  access := fun i r => if i then (r idle ∨ r heads) else model.access () r
  here := by
    intro i r h
    cases i <;> exact .inl h
  larger := by
    intro i r s hr sub
    cases i
    · exact model.larger () r s hr sub
    · exact Or.elim (show r idle ∨ r heads from hr) (fun h => .inl (sub _ h))
        (fun h => .inr (sub _ h))
  possible := by
    intro i r h
    cases i
    · exact model.possible () r h
    · exact Or.elim (show r idle ∨ r heads from h) (fun h => ⟨idle, h⟩) (fun h => ⟨heads, h⟩)

theorem at_two_slots (p : Region Outcome) :
    twoSlots.Original p ↔ p idle ∧ p heads := by
  constructor
  · intro h
    obtain ⟨v, hv, hp⟩ := h.2 true (point heads) (.inr rfl)
    exact ⟨h.1, (show v = heads from hv) ▸ hp⟩
  · rintro ⟨ha, hh⟩
    refine ⟨ha, ?_⟩
    intro i r hr
    cases i
    · exact Or.elim (show r idle ∨ (r heads ∧ r tails) from hr)
        (fun h => ⟨idle, h, ha⟩) (fun h => ⟨heads, h.1, hh⟩)
    · exact Or.elim (show r idle ∨ r heads from hr)
        (fun h => ⟨idle, h, ha⟩) (fun h => ⟨heads, h, hh⟩)

theorem separate_slots : Beta twoSlots.Original ∧ ¬ twoSlots.ExactPoints ∧
    twoSlots.Exact false (pair heads tails) ∧ twoSlots.access true (point heads) ∧
    twoSlots.Original noTails ∧ ¬ twoSlots.Revised noTails := by
  have e : twoSlots.Exact false (pair heads tails) :=
    fork_exact_pair (by decide : idle ≠ heads) (by decide : idle ≠ tails)
  refine ⟨?_, fun pts => (by decide : heads ≠ tails)
    (pts false _ e _ _ (.inl rfl) (.inr rfl)), e, .inr rfl, ?_, ?_⟩
  · intro p q hp hi
    obtain ⟨pa, ph⟩ := (at_two_slots _).mp hp
    obtain ⟨ia, ih⟩ := (at_two_slots _).mp hi
    exact (at_two_slots q).mpr ⟨ia pa, ih ph⟩
  · apply (at_two_slots _).mpr
    unfold noTails
    decide
  · intro h
    exact h.2 false _ e tails (.inr rfl) rfl
end Coin

-- Actual worlds encode independent past and law bits. There is one history
-- per pair. The next observable is their equality. The single alternative
-- flips exactly one bit without letting the agent specify which.
namespace Switch
abbrev History := Bool × Bool
def past (a : History) : Region History := fun v => v.1 = a.1
def laws (a : History) : Region History := fun v => v.2 = a.2
def outcome (a : History) : Region History := fun v => (v.1 = v.2 ↔ a.1 = a.2)
def flipPast (a : History) : History := (!a.1, a.2)
def flipLaw (a : History) : History := (a.1, !a.2)
def model (a : History) := fork a (flipPast a) (flipLaw a)

theorem full_determination (a : History) : DeterminismAt a (past a) (laws a) :=
  (determinism_iff_unique _ _ _).mpr (fun _ hp hl => Prod.ext hp hl)

theorem flip_facts (a : History) :
    a ≠ flipPast a ∧ a ≠ flipLaw a ∧
    ¬ outcome a (flipPast a) ∧ ¬ outcome a (flipLaw a) := by
  obtain ⟨x, y⟩ := a
  cases x <;> cases y <;> simp [flipPast, flipLaw, outcome]

-- All numbered lines through 6 hold under the original reading.
-- Line 7 fails. The example even determines every actual truth.
theorem last_step_fails (a : History) :
    DeterminismAt a (past a) (laws a) ∧
    Determines (past a) (laws a) (outcome a) ∧
    Box (implies (past a) (implies (laws a) (outcome a))) ∧
    (model a).Original (implies (past a) (implies (laws a) (outcome a))) ∧
    (model a).Original (past a) ∧
    (model a).Original (implies (laws a) (outcome a)) ∧
    (model a).Original (laws a) ∧
    ¬ (model a).Original (outcome a) := by
  have h := full_determination a (outcome a) Iff.rfl
  have box := exportation _ _ _ h
  have hp : (model a).Original (past a) := (fork_original _ _ _ _).mpr ⟨rfl, .inr rfl⟩
  have hl : (model a).Original (laws a) := (fork_original _ _ _ _).mpr ⟨rfl, .inl rfl⟩
  refine ⟨full_determination a, h, box, (model a).original_alpha _ box, hp,
    first_transfer (model a).original_closure _ _ _ h hp, hl, ?_⟩
  intro ho
  exact Or.elim ((fork_original _ _ _ _).mp ho).2 (flip_facts a).2.2.1 (flip_facts a).2.2.2

theorem cost_of_repairs (a : History) :
    ¬ (model a).Original (both (past a) (laws a)) ∧
    ¬ (model a).Revised (past a) ∧ ¬ (model a).Revised (laws a) := by
  have h := flip_facts a
  have h7 := (last_step_fails a).2.2.2.2.2.2.2
  refine ⟨fun joint => h7 (joint_transfer (model a).original_closure _ _ _
    ((last_step_fails a).2.1) joint), ?_, ?_⟩
  · intro hp
    exact h.1 (Prod.ext ((fork_revised h.1 h.2.1 _).mp hp).2.1.symm rfl)
  · intro hl
    exact h.2.1 (Prod.ext rfl ((fork_revised h.1 h.2.1 _).mp hl).2.2.symm)
-- Full determinism and the two revised premises are jointly satisfiable
-- even when past, laws and target are all contingent. This frame permits
-- no departures from the actual point, as exact_collapse below predicts.
theorem full_positive (a : History) :
    DeterminismAt a (past a) (laws a) ∧ (fork a a a).Covered ∧
    (fork a a a).Revised (past a) ∧ (fork a a a).Revised (laws a) ∧
    (fork a a a).Revised (outcome a) ∧
    ¬ Box (past a) ∧ ¬ Box (laws a) ∧ ¬ Box (outcome a) := by
  have actual (p : Region History) (ha : p a) : (fork a a a).Revised p := by
    refine ⟨ha, ?_⟩
    intro i r hr v hv
    have hra : r a := Or.elim hr.1 id And.left
    have e : v = a := hr.2 (point a) (.inl rfl)
      (fun z hz => (show z = a from hz).symm ▸ hra) v hv
    exact e.symm ▸ ha
  have h := flip_facts a
  refine ⟨full_determination a,
    (fork a a a).covered_of_finite [(true,true),(true,false),(false,true),(false,false)] ?_,
    actual _ rfl, actual _ rfl, actual _ Iff.rfl,
    fun hp => h.1 (Prod.ext (hp (flipPast a)).symm rfl),
    fun hl => h.2.1 (Prod.ext rfl (hl (flipLaw a)).symm),
    fun ho => h.2.2.1 (ho (flipPast a))⟩
  rintro ⟨x, y⟩
  cases x <;> cases y <;> simp

end Switch

-- A direct test of premise independence. A third bit records
-- irrelevant variation even when past and law bits are both preserved.
namespace Independence
abbrev H := Bool × Bool × Bool
def a : H := (false, false, false)
def past : Region H := fun v => v.1 = false
def laws : Region H := fun v => v.2.1 = false
def action : Region H := fun v => v.1 = v.2.1
def keep : H := (false, false, true)
def varyP : H := (true, false, true)
def varyL : H := (false, true, true)
def n (v : H) := (fork a v v).Revised

theorem independent :
    Determines past laws action ∧ ¬Box action ∧
    (n keep past ∧ n keep laws ∧ n keep action ∧ ¬ n keep (point a)) ∧
    (¬n varyP past ∧ n varyP laws ∧ ¬n varyP action) ∧
    (n varyL past ∧ ¬n varyL laws ∧ ¬n varyL action) := by
  have hk : a ≠ keep := by decide
  have hp : a ≠ varyP := by decide
  have hl : a ≠ varyL := by decide
  refine ⟨fun _ h => Eq.trans h.1 (Eq.symm h.2),
    fun h => (by decide : true ≠ false) (h varyP), ?_⟩
  unfold n
  simp only [fork_revised hk hk, fork_revised hp hp, fork_revised hl hl]
  unfold past laws action point
  decide
end Independence

namespace Frame
variable (f : Frame W I)

-- The union of exact regions, with the actual world included explicitly.
def Core (v : W) : Prop :=
  v = f.actual ∨ ∃ i r, f.Exact i r ∧ r v

theorem revised_iff_core (p : Region W) : f.Revised p ↔ Sub f.Core p := by
  constructor
  · intro h v hv
    rcases hv with e | ⟨i, r, he, hr⟩
    · exact e.symm ▸ h.1
    · exact h.2 i r he v hr
  · intro h
    exact ⟨h _ (.inl rfl), fun i r he v hr => h v (.inr ⟨i, r, he, hr⟩)⟩

-- Coverage is sufficient. The exact requirement is that every accessible
-- region has nonempty intersection with the core.
theorem bridge_iff_core :
    (∀ p, f.Revised p → f.Original p) ↔ f.Original f.Core := by
  constructor
  · intro h
    exact h _ ((f.revised_iff_core _).mpr (fun _ hv => hv))
  · intro h p hp
    exact f.original_closure _ _ h ((f.revised_iff_core _).mp hp)

-- All actual truths follow from full determination and the revised
-- fixedness premises, so all exact regions must collapse to the actual point.
theorem exact_collapse (past laws : Region W) (h : DeterminismAt f.actual past laws)
    (hp : f.Revised past) (hl : f.Revised laws) :
    ∀ v, f.Core v ↔ v = f.actual := by
  have actual := f.revised_argument _ _ _ (h (point f.actual) rfl) hp hl
  exact fun v => ⟨(f.revised_iff_core _).mp actual v, fun e => .inl e⟩
end Frame

-- An infinite descending chain can leave some accessible regions without
-- a minimal one. The revised rules can then succeed while choice remains.
namespace NoMinimum

def tails : Frame Nat Unit where
  actual := 0
  slot := ()
  access := fun _ r => r 0 ∨ ∃ n, ∀ v, n ≤ v → r v
  here := fun _ _ h => .inl h
  larger := by
    intro _ _ _ h sub
    rcases h with h0 | ⟨n, hn⟩
    · exact .inl (sub 0 h0)
    · exact .inr ⟨n, fun v hv => sub _ (hn v hv)⟩
  possible := by
    intro _ _ h
    rcases h with h0 | ⟨n, hn⟩
    · exact ⟨0, h0⟩
    · exact ⟨n, hn _ (Nat.le_refl _)⟩

theorem only_actual : tails.Revised (point 0) := by
  refine ⟨rfl, ?_⟩
  intro i r hr
  rcases hr.1 with ha | ⟨n, hn⟩
  · exact hr.2 (point 0) (.inl rfl) (fun v hv => (show v = 0 from hv).symm ▸ ha)
  · have cut : tails.access i (fun v => n + 1 ≤ v) := .inr ⟨n + 1, fun _ h => h⟩
    have impossible := hr.2 _ cut (fun v hv => hn v (Nat.le_of_succ_le hv)) n
      (hn n (Nat.le_refl n))
    exact False.elim ((Nat.not_succ_le_self n) impossible)

theorem fails : tails.Revised (point 0) ∧ tails.Can (neg (point 0)) ∧
    ¬ tails.Original (point 0) ∧ ¬ tails.Covered := by
  have escape : tails.Can (neg (point 0)) :=
    ⟨(), .inr ⟨1, fun v hv => Nat.ne_of_gt hv⟩⟩
  have hn := fun h => ((tails.original_iff_no_escape _).mp h) escape
  exact ⟨only_actual, escape, hn, fun base => hn (tails.revised_to_original base _ only_actual)⟩
end NoMinimum

-- Baker (2008), Parts I and II, in the full algebra of truth sets.
-- Independence here means neither region entails the other.
namespace Frame
variable (f : Frame W I)
def InfiniteSeries : Prop :=
  ∀ i r, f.access i r → ¬r f.actual →
    ∃ s, ¬ Sub r s ∧ ¬ Sub s r ∧ f.access i (both r s)

theorem exact_actual (i : I) : f.Exact i (point f.actual) := by
  refine ⟨f.here i _ rfl, ?_⟩
  intro s hs sub
  obtain ⟨v, hv⟩ := f.possible i s hs
  have e : v = f.actual := sub v hv
  have ha : s f.actual := e ▸ hv
  exact fun w hw => (show w = f.actual from hw).symm ▸ ha

theorem baker_iff :
    f.InfiniteSeries ↔ ∀ p, f.Revised p ↔ p f.actual := by
  constructor
  · intro inf p
    refine ⟨And.left, ?_⟩
    intro hp
    refine ⟨hp, ?_⟩
    intro i r hr v hv
    by_cases ha : r f.actual
    · have e : v = f.actual := hr.2 (point f.actual) (f.exact_actual i).1
        (fun w hw => (show w = f.actual from hw).symm ▸ ha) v hv
      exact e.symm ▸ hp
    · obtain ⟨s, ns, _, h⟩ := inf i r hr.1 ha
      exact False.elim (ns (fun x hx => (hr.2 _ h (fun _ h' => h'.1) x hx).2))
  · intro collapses i r hr hna
    have exactPoint : f.Revised (point f.actual) := (collapses _).mpr rfl
    apply Classical.byContradiction
    intro none
    have exactRegion : f.Exact i r := by
      refine ⟨hr, ?_⟩
      intro t ht sub
      apply Classical.byContradiction
      intro strict
      let s := either (point f.actual) t
      have independent : ¬Sub r s := by
        intro h
        apply strict
        intro x hx
        rcases h x hx with e | htx
        · exact False.elim (hna ((show x = f.actual from e) ▸ hx))
        · exact htx
      exact none ⟨s, independent, (fun h => hna (h _ (.inl rfl))),
        f.larger i t _ ht (fun x hx => ⟨sub _ hx, .inr hx⟩)⟩
    obtain ⟨x, hx⟩ := f.possible i r hr
    have e : x = f.actual := exactPoint.2 i r exactRegion x hx
    exact hna (e ▸ hx)
end Frame

namespace NoMinimum
theorem instance_of_series : tails.InfiniteSeries := by
  apply tails.baker_iff.mpr
  intro p
  refine ⟨And.left, ?_⟩
  intro hp
  apply (tails.revised_iff_core p).mpr
  intro v hv
  have e : v = tails.actual := (tails.revised_iff_core _).mp only_actual v hv
  exact e.symm ▸ hp

-- An infinite descending sequence alone need not establish Baker's premise.
-- Every member of the sequence can still include a fixed accessible point.
def floorModel := fork 0 1 1
def shrink (n : Nat) : Region Nat := fun v => v = 1 ∨ n + 2 ≤ v
theorem chain_with_floor :
    (∀ n, floorModel.access () (shrink n) ∧ ¬ shrink n 0 ∧
      Sub (shrink (n+1)) (shrink n) ∧ ¬ Sub (shrink n) (shrink (n+1))) ∧
    ¬ floorModel.InfiniteSeries := by
  constructor
  · intro n
    refine ⟨.inr ⟨.inl rfl, .inl rfl⟩, ?_, ?_, ?_⟩
    · unfold shrink
      omega
    · unfold Sub shrink
      intro v
      omega
    · intro sub
      have h := sub (n+2) (.inr (Nat.le_refl _))
      unfold shrink at h
      omega
  · intro inf
    have h : floorModel.Revised (point 0) := (floorModel.baker_iff.mp inf _).mpr rfl
    exact (by decide : (1 : Nat) ≠ 0)
      (h.2 () _ (fork_exact_pair (by decide : (0 : Nat) ≠ 1)
        (by decide : (0 : Nat) ≠ 1)) 1 (.inl rfl))
end NoMinimum

/-! ## 5. When does a failed rule defeat *full* determination?

A truth set c supplies two colours. An opportunity excluding the actual
world must contain a world of each colour. No cardinality restriction.
-/
namespace Frame
variable (f : Frame W I)
def TwoColourable : Prop :=
  ∃ c : Region W, ∀ i r, f.access i r → ¬r f.actual →
    (∃ x, r x ∧ c x) ∧ (∃ y, r y ∧ ¬c y)

def CompatiblePremises : Prop :=
  ∃ past laws, DeterminismAt f.actual past laws ∧ f.Original past ∧ f.Original laws

def FullFailure : Prop :=
  ∃ past laws p, DeterminismAt f.actual past laws ∧ f.Original past ∧
    f.Original laws ∧ p f.actual ∧ ¬ f.Original p

theorem compatible_iff_colourable : f.CompatiblePremises ↔ f.TwoColourable := by
  constructor
  · rintro ⟨past, laws, d, hp, hl⟩
    refine ⟨past, ?_⟩
    intro i r hr ha
    obtain ⟨y, hy, hly⟩ := hl.2 i r hr
    refine ⟨hp.2 i r hr, y, hy, ?_⟩
    intro hpy
    have e := (determinism_iff_unique _ _ _).mp d y hpy hly
    exact ha (e ▸ hy)
  · rintro ⟨c, hc⟩
    let past : Region W := fun x => x = f.actual ∨ c x
    let laws : Region W := fun x => x = f.actual ∨ ¬ c x
    refine ⟨past, laws, (determinism_iff_unique _ _ _).mpr ?_,
      ⟨.inl rfl, ?_⟩, ⟨.inl rfl, ?_⟩⟩
    · intro v hv hl
      rcases hv with e | h
      · exact e
      · exact hl.resolve_right (fun hn => hn h)
    · intro i r hr
      by_cases ha : r f.actual
      · exact ⟨_, ha, .inl rfl⟩
      · obtain ⟨v, hv, cv⟩ := (hc i r hr ha).1
        exact ⟨v, hv, .inr cv⟩
    · intro i r hr
      by_cases ha : r f.actual
      · exact ⟨_, ha, .inl rfl⟩
      · obtain ⟨v, hv, cv⟩ := (hc i r hr ha).2
        exact ⟨v, hv, .inr cv⟩

theorem full_failure_iff :
    f.FullFailure ↔ f.Can (neg (point f.actual)) ∧ f.TwoColourable := by
  constructor
  · rintro ⟨past, laws, p, d, hp, hl, ht, hn⟩
    refine ⟨?_, f.compatible_iff_colourable.mp ⟨past, laws, d, hp, hl⟩⟩
    apply Classical.byContradiction
    intro no
    have ha := (f.original_iff_no_escape _).mpr no
    exact hn (f.original_closure _ _ ha (fun v h => (show v = f.actual from h).symm ▸ ht))
  · rintro ⟨escape, c⟩
    obtain ⟨past, laws, d, hp, hl⟩ := f.compatible_iff_colourable.mpr c
    exact ⟨past, laws, point f.actual, d, hp, hl, rfl,
      fun hn => ((f.original_iff_no_escape _).mp hn) escape⟩
end Frame

namespace Triangle
inductive World where
  | actual | red | green | blue
  deriving DecidableEq
open World
def model : Frame World Unit where
  actual := actual
  slot := ()
  access := fun _ r => r actual ∨ (r red ∧ r green) ∨ (r green ∧ r blue) ∨ (r blue ∧ r red)
  here := fun _ _ h => .inl h
  larger := by
    intro _ r s h sub
    rcases h with ha | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
    · exact .inl (sub _ ha)
    · exact .inr (.inl ⟨sub _ x, sub _ y⟩)
    · exact .inr (.inr (.inl ⟨sub _ x, sub _ y⟩))
    · exact .inr (.inr (.inr ⟨sub _ x, sub _ y⟩))
  possible := by
    intro _ r h
    rcases h with ha | ⟨x,_⟩ | ⟨x,_⟩ | ⟨x,_⟩
    · exact ⟨_, ha⟩
    · exact ⟨_, x⟩
    · exact ⟨_, x⟩
    · exact ⟨_, x⟩

theorem no_colouring : ¬ model.TwoColourable := by
  rintro ⟨c, h⟩
  have diff (x y : World) (ax : actual ≠ x) (ay : actual ≠ y)
      (edge : model.access () (pair x y)) : c x ↔ ¬c y := by
    obtain ⟨⟨u, hu, cu⟩, ⟨v, hv, nv⟩⟩ := h () _ edge (fun ha => Or.elim ha ax ay)
    constructor
    · intro cx cy
      rcases hv with vx | vy
      · exact nv ((show v = x from vx).symm ▸ cx)
      · exact nv ((show v = y from vy).symm ▸ cy)
    · intro ny
      rcases hu with ux | uy
      · exact (show u = x from ux) ▸ cu
      · exact False.elim (ny ((show u = y from uy) ▸ cu))
  have rg := diff red green (by decide) (by decide) (.inr (.inl ⟨.inl rfl, .inr rfl⟩))
  have gb := diff green blue (by decide) (by decide) (.inr (.inr (.inl ⟨.inl rfl, .inr rfl⟩)))
  have br := diff blue red (by decide) (by decide) (.inr (.inr (.inr ⟨.inl rfl, .inr rfl⟩)))
  by_cases cr : c red
  · exact br.mp (Classical.byContradiction fun nb => rg.mp cr (gb.mpr nb)) cr
  · exact cr (rg.mpr (fun cg => gb.mp cg (br.mpr cr)))

theorem separation :
    ¬ Beta model.Original ∧ model.Can (neg (point actual)) ∧
    ¬ model.CompatiblePremises ∧ ¬ model.FullFailure := by
  have noRed : ¬ model.Can (point red) := by
    rintro ⟨_, ha | ⟨_, hg⟩ | ⟨hg, _⟩ | ⟨hb, _⟩⟩
    · exact (by decide : actual ≠ red) ha
    · exact (by decide : green ≠ red) hg
    · exact (by decide : green ≠ red) hg
    · exact (by decide : blue ≠ red) hb
  have noGreen : ¬ model.Can (point green) := by
    rintro ⟨_, ha | ⟨hr, _⟩ | ⟨_, hb⟩ | ⟨hb, _⟩⟩
    · exact (by decide : actual ≠ green) ha
    · exact (by decide : red ≠ green) hr
    · exact (by decide : blue ≠ green) hb
    · exact (by decide : blue ≠ green) hb
  have union : model.Can (pair red green) := ⟨(), .inr (.inl ⟨.inl rfl, .inr rfl⟩)⟩
  refine ⟨fun b => Or.elim ((model.original_beta_iff_prime.mp b) _ _ union) noRed noGreen,
    ⟨(), .inr (.inl ⟨(by decide : red ≠ actual), (by decide : green ≠ actual)⟩)⟩,
    fun h => no_colouring (model.compatible_iff_colourable.mp h),
    fun h => no_colouring (model.full_failure_iff.mp h).2⟩
end Triangle

/-! ## 6. Action-based interpretation and a test of exact access

Each performable act has a nonempty set of relevant counterfactual
outcomes. No probability measure or global similarity ordering is assumed.
-/
structure Menu (W I A : Type) where
  actual : W
  slot : I
  available : I → A → Prop
  outcomes : I → A → Region W
  succeeds : ∀ i a, available i a → ∃ w, outcomes i a w

namespace Menu
variable {A : Type} (m : Menu W I A)
def Would (i : I) (a : A) (p : Region W) : Prop := Sub (m.outcomes i a) p
def CounterN (p : Region W) : Prop :=
  p m.actual ∧ ¬ ∃ i a, m.available i a ∧ m.Would i a (neg p)
def EveryAct (p : Region W) : Prop :=
  p m.actual ∧ ∀ i a, m.available i a → m.Would i a p
def CEM : Prop :=
  ∀ i a, m.available i a → ∀ p, m.Would i a p ∨ m.Would i a (neg p)
def Single : Prop :=
  ∀ i a, m.available i a → ∀ v w, m.outcomes i a v → m.outcomes i a w → v = w

def asFrame : Frame W I where
  actual := m.actual
  slot := m.slot
  access := fun i r => r m.actual ∨ ∃ a, m.available i a ∧ m.Would i a r
  here := fun _ _ h => .inl h
  larger := by
    intro _ _ _ h sub
    rcases h with ha | ⟨a, hcan, hw⟩
    · exact .inl (sub _ ha)
    · exact .inr ⟨a, hcan, fun v h => sub v (hw v h)⟩
  possible := by
    intro i _ h
    rcases h with ha | ⟨a, hcan, hw⟩
    · exact ⟨_, ha⟩
    · obtain ⟨v, hv⟩ := m.succeeds i a hcan
      exact ⟨v, hw _ hv⟩

theorem counter_iff_original (p : Region W) :
    m.CounterN p ↔ m.asFrame.Original p := by
  rw [m.asFrame.original_iff_no_escape]
  constructor
  · rintro ⟨hp, hn⟩ ⟨i, h⟩
    rcases h with h0 | ⟨a, ha, hw⟩
    · exact h0 hp
    · exact hn ⟨i, a, ha, hw⟩
  · intro hn
    exact ⟨Classical.byContradiction (fun h => hn ⟨m.slot, .inl h⟩),
      fun ⟨i, a, ha, hw⟩ => hn ⟨i, .inr ⟨a, ha, hw⟩⟩⟩

-- With full propositions, conditional excluded middle for available
-- actions is equivalent to uniqueness of their selected outcomes.
theorem cem_iff_single : m.CEM ↔ m.Single := by
  constructor
  · intro c i a h v w hv hw
    rcases c i a h (point w) with yes | no
    · exact yes _ hv
    · exact False.elim (no _ hw rfl)
  · intro s i a h p
    obtain ⟨v, hv⟩ := m.succeeds i a h
    by_cases hp : p v
    · exact .inl (fun w hw => (s _ _ h v w hv hw) ▸ hp)
    · exact .inr (fun w hw => (s _ _ h v w hv hw) ▸ hp)

theorem counter_iff_every_of_cem (cem : m.CEM) (p : Region W) :
    m.CounterN p ↔ m.EveryAct p := by
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp, ?_⟩
    intro i a h
    exact (cem i a h p).resolve_right (fun hw => hn ⟨i, a, h, hw⟩)
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rintro ⟨i, a, ha, hn⟩
    obtain ⟨v, hv⟩ := m.succeeds i a ha
    exact hn v hv (h i a ha v hv)

theorem every_act_rules :
    Alpha m.EveryAct ∧ Beta m.EveryAct := by
  constructor
  · exact fun _ h => ⟨h _, fun _ _ _ v _ => h v⟩
  · intro p q hp hi
    exact ⟨hi.1 hp.1, fun i a h v hv => hi.2 i a h v hv (hp.2 i a h v hv)⟩

theorem rules_of_cem (cem : m.CEM) :
    Alpha m.CounterN ∧ Beta m.CounterN ∧ Agglomeration m.CounterN := by
  have a : Alpha m.CounterN :=
    fun _ h => (m.counter_iff_original _).mpr (m.asFrame.original_alpha _ h)
  have b : Beta m.CounterN := by
    intro p q hp hi
    exact (m.counter_iff_every_of_cem cem _).mpr (m.every_act_rules.2 p q
      ((m.counter_iff_every_of_cem cem _).mp hp) ((m.counter_iff_every_of_cem cem _).mp hi))
  exact ⟨a, b, agglomerate_from_rules a b⟩

-- The intuitive action reading on p. 9 and the minimum-region reading
-- agree if every relevant outcome belongs to the exact core.
theorem every_to_revised (p : Region W) (e : m.EveryAct p) : m.asFrame.Revised p := by
  refine ⟨e.1, ?_⟩
  intro i r hr
  rcases hr.1 with ha | ⟨a, hcan, hw⟩
  · have sub : Sub r (point m.actual) :=
      hr.2 _ (.inl rfl) (fun v hv => (show v = m.actual from hv).symm ▸ ha)
    exact fun v hv => (show v = m.actual from sub v hv).symm ▸ e.1
  · have sub : Sub r (m.outcomes i a) :=
      hr.2 _ (.inr ⟨a, hcan, fun _ h => h⟩) hw
    exact fun v hv => e.2 i a hcan v (sub v hv)

theorem revised_to_every_iff :
    (∀ p, m.asFrame.Revised p → m.EveryAct p) ↔
    ∀ i a, m.available i a → Sub (m.outcomes i a) m.asFrame.Core := by
  constructor
  · intro tr
    exact (tr _ ((m.asFrame.revised_iff_core _).mpr (fun _ h => h))).2
  · intro c p h
    exact ⟨h.1, fun i a ha v hv =>
      (m.asFrame.revised_iff_core p).mp h v (c i a ha v hv)⟩

-- Sufficient conditions for the action gloss. If an action reaches the
-- actual world, its selected outcomes are confined to that world. Within
-- a slot, no available action has a strictly finer set than another.
def Centered : Prop :=
  ∀ i a, m.available i a → m.outcomes i a m.actual → Sub (m.outcomes i a) (point m.actual)
def NoRefinement : Prop :=
  ∀ i a b, m.available i a → m.available i b →
    Sub (m.outcomes i b) (m.outcomes i a) → Sub (m.outcomes i a) (m.outcomes i b)

theorem exact_actions_iff :
    (∀ i a, m.available i a → m.asFrame.Exact i (m.outcomes i a)) ↔
      m.Centered ∧ m.NoRefinement := by
  constructor
  · intro h
    constructor
    · intro i a ha h0
      exact (h i a ha).2 (point m.actual) (.inl rfl)
        (fun v hv => (show v = m.actual from hv).symm ▸ h0)
    · intro i a b ha hb sub
      exact (h i a ha).2 _ (.inr ⟨b, hb, fun _ h' => h'⟩) sub
  · rintro ⟨centered, flat⟩ i a ha
    refine ⟨.inr ⟨a, ha, fun _ h => h⟩, ?_⟩
    intro s hs sub v hv
    rcases hs with h0 | ⟨b, hb, hw⟩
    · have e : v = m.actual := centered i a ha (sub _ h0) v hv
      exact e.symm ▸ h0
    · exact hw v (flat i a b ha hb (fun w h => sub w (hw w h)) v hv)

theorem action_reading (c : m.Centered) (flat : m.NoRefinement) (p : Region W) :
    m.asFrame.Revised p ↔ m.EveryAct p := by
  have exacts := m.exact_actions_iff.mpr ⟨c, flat⟩
  exact ⟨fun h => ⟨h.1, fun i a ha => h.2 i _ (exacts i a ha)⟩,
    m.every_to_revised p⟩

-- One opportunity, two actions. False is a loose toss, true a controlled
-- placement. These are outcome descriptions, not complete microhistories.
open Coin Coin.Outcome
def nested : Menu Outcome Unit Bool where
  actual := idle
  slot := ()
  available := fun _ _ => True
  outcomes := fun _ b => if b then point heads else pair heads tails
  succeeds := by
    intro _ b _
    cases b
    · exact ⟨heads, .inl rfl⟩
    · exact ⟨heads, rfl⟩

theorem nested_case :
    nested.asFrame.Covered ∧ nested.asFrame.Revised noTails ∧
    ¬ nested.EveryAct noTails ∧ ¬ nested.CEM ∧ Beta nested.CounterN := by
  have equ (p : Region Outcome) : nested.CounterN p ↔ p idle ∧ p heads := by
    constructor
    · rintro ⟨ha, hn⟩
      refine ⟨ha, Classical.byContradiction ?_⟩
      intro nh
      exact hn ⟨(), true, True.intro, fun v hv =>
        (show v = heads from hv).symm ▸ nh⟩
    · rintro ⟨ha, hh⟩
      refine ⟨ha, ?_⟩
      rintro ⟨i, b, _, h⟩
      cases b
      · exact h heads (.inl rfl) hh
      · exact h heads rfl hh
  refine ⟨nested.asFrame.covered_of_finite [idle, heads, tails] (by intro v; cases v <;> simp),
    ?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold noTails; decide, ?_⟩
    intro i r hr v hv
    rcases hr.1 with ha | ⟨b, _, hw⟩
    · have e : v = idle := hr.2 (point idle) (.inl rfl)
        (fun w h => (show w = idle from h).symm ▸ ha) v hv
      exact e.symm ▸ (by decide : idle ≠ tails)
    · have hh : r heads := by
        cases b
        · exact hw heads (.inl rfl)
        · exact hw heads rfl
      have e : v = heads := hr.2 (point heads) (.inr ⟨true, True.intro, fun _ h => h⟩)
        (fun w h => (show w = heads from h).symm ▸ hh) v hv
      exact e.symm ▸ (by decide : heads ≠ tails)
  · exact fun h => h.2 () false True.intro tails (.inr rfl) rfl
  · intro h
    exact (by decide : heads ≠ tails)
      (nested.cem_iff_single.mp h () false True.intro _ _ (.inl rfl) (.inr rfl))
  · intro p q hp hi
    obtain ⟨pa, ph⟩ := (equ _).mp hp
    obtain ⟨ia, ih⟩ := (equ _).mp hi
    exact (equ _).mpr ⟨ia pa, ih ph⟩
end Menu

/-! ## 7. List (2019). Two levels of description

For two instants a shared prefix is just a shared initial state. Possibility
is relative to that prefix. A proposition on a coarse space pulls back to
a proposition on its finer realizations. The converse needs justification.
-/
namespace Levels
variable {H X A B : Type}

def Necessary (prefixOf : H → X) (h : H) : Operator H :=
  fun p => ∀ v, prefixOf v = prefixOf h → p v

theorem relative_rules (prefixOf : H → X) (h : H) :
    Alpha (Necessary prefixOf h) ∧ Beta (Necessary prefixOf h) :=
  ⟨fun _ hp v _ => hp v, fun _ _ hp hi v e => hi v e (hp v e)⟩

theorem within_level (prefixOf : H → X) (h : H) (past laws p : Region H)
    (d : Necessary prefixOf h (implies (both past laws) p))
    (hp : Necessary prefixOf h past) (hl : Necessary prefixOf h laws) :
    Necessary prefixOf h p := by
  have b := (relative_rules prefixOf h).2
  have curried : Necessary prefixOf h (implies past (implies laws p)) :=
    fun v hv hvp hvl => d v hv ⟨hvp, hvl⟩
  exact b _ _ hl (b _ _ hp curried)

def Descends (view : H → A) (p : Region H) : Prop :=
  ∃ q : Region A, ∀ h, p h ↔ q (view h)

theorem descends_iff_constant (view : H → A) (p : Region H) :
    Descends view p ↔ ∀ x y, view x = view y → (p x ↔ p y) := by
  constructor
  · rintro ⟨q, h⟩ x y e
    exact (h x).trans ((congrArg q e).to_iff.trans (h y).symm)
  · intro h
    refine ⟨fun a => ∃ x, view x = a ∧ p x, ?_⟩
    intro y
    exact ⟨fun hy => ⟨y, rfl, hy⟩,
      fun ⟨x, hx, hp⟩ => (h x y hx).mp hp⟩

-- Necessary and sufficient for transferring every observable claim at h.
-- Each outcome allowed by a coarse prefix needs a matching realization
-- already allowed by that particular fine prefix.
theorem transfer_iff_realizable (fine : H → X) (coarse : H → A)
    (obs : H → B) (h : H) :
    (∀ p : Region B, Necessary fine h (fun x => p (obs x)) →
      Necessary coarse h (fun x => p (obs x))) ↔
    ∀ y, coarse y = coarse h → ∃ z, fine z = fine h ∧ obs z = obs y := by
  constructor
  · intro tr
    exact tr (fun b => ∃ z, fine z = fine h ∧ obs z = b)
      (fun z he => ⟨z, he, rfl⟩)
  · intro lift p hp y hy
    obtain ⟨z, hz, e⟩ := lift y hy
    rw [← e]
    exact hp z hz

-- A deterministic transition in a physical state space X. Each x indexes
-- the legal history (x, step x). The coarse history records both instants.
def history (step : X → X) (view : X → A) (x : X) : A × A :=
  (view x, view (step x))

theorem transfer_iff_stable (step : X → X) (view : X → A) :
    (∀ h, ∀ p : Region A,
      Necessary id h (fun x => p (view (step x))) →
      Necessary view h (fun x => p (view (step x)))) ↔
    ∀ x y, view x = view y → view (step x) = view (step y) := by
  constructor
  · intro tr x y e
    have witness := (transfer_iff_realizable id view (fun x => view (step x)) y).mp (tr y) x e
    obtain ⟨z, hz, eq⟩ := witness
    have hy : z = y := hz
    exact hy ▸ eq.symm
  · intro stable h
    apply (transfer_iff_realizable id view (fun x => view (step x)) h).mpr
    intro y hy
    exact ⟨h, rfl, (stable y h hy).symm⟩

abbrev Micro := Bool × Bool × Bool
def visible (x : Micro) := x.1
def step (x : Micro) : Micro := (x.2.1, x.2.1, x.2.2)
def actual : Micro := (false, false, false)
def twin : Micro := (false, false, true)
def rival : Micro := (false, true, false)
def microPast := point actual
def macroPast : Region Micro := fun x => visible x = visible actual
-- Only histories generated by the fixed transition are in the domain.
def governing : Region Micro := fun _ => True
def staysDark : Region Micro := fun x => visible (step x) = false

theorem distinction :
    Necessary id actual (implies (both microPast governing) staysDark) ∧
    Necessary id actual microPast ∧ Necessary id actual governing ∧
    Necessary id actual staysDark ∧
    Necessary visible actual macroPast ∧ Necessary visible actual governing ∧
    ¬ Necessary visible actual (implies (both macroPast governing) staysDark) ∧
    ¬ Necessary visible actual staysDark ∧
    Descends (history step visible) staysDark ∧
    ¬ Descends (history step visible) microPast := by
  have hd : Necessary id actual (implies (both microPast governing) staysDark) := by
    intro x hx _
    rw [show x = actual from hx]
    rfl
  have hp : Necessary id actual microPast := fun _ e => e
  have hl : Necessary id actual governing := fun _ _ => True.intro
  have diff : ¬ staysDark rival := by unfold staysDark; decide
  refine ⟨hd, hp, hl, within_level id actual _ _ _ hd hp hl, fun _ e => e, fun _ _ => True.intro,
    fun d => diff (d rival rfl ⟨rfl, True.intro⟩), fun h => diff (h rival rfl),
    ⟨fun v => v.2 = false, fun _ => Iff.rfl⟩, ?_⟩
  intro d
  have e : microPast twin := ((descends_iff_constant _ _).mp d actual twin rfl).mp rfl
  exact (by decide : twin ≠ actual) e

-- Many-to-one representation alone does not force branching.
def stableStep (x : Micro) : Micro := (!x.1, x.2.1, x.2.2)
theorem many_to_one_without_branching :
    (∃ x y, x ≠ y ∧ visible x = visible y) ∧
    (∀ h, ∀ p : Region Bool,
      Necessary id h (fun x => p (visible (stableStep x))) →
      Necessary visible h (fun x => p (visible (stableStep x)))) := by
  refine ⟨⟨actual, twin, by decide, rfl⟩, (transfer_iff_stable stableStep visible).mpr ?_⟩
  intro x y e
  exact congrArg Bool.not e
end Levels

end Reconstruction

-- Audited declarations. Proofs use only Lean's standard logical principles.

end Philosophy.Arguments.ConsequenceArgument
end
