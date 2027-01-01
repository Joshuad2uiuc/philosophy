module

public import Std

/-!
# Mill — The case for free speech

Does helping a listener get the answer right settle whether a speaker should be free to speak
in a particular setting?
-/

@[expose] public section
namespace Philosophy.Arguments.FreeSpeech

namespace Reconstruction

variable {W O M S A B : Type}

-- An opportunity to answer a question correctly in every live situation.
-- The investigator must give the same answer on identical evidence.
def Answerable (see : W → O) (target : W → A) : Prop :=
  ∃ rule : O → A, ∀ w, rule (see w) = target w

theorem answer_iff [Nonempty A] (see : W → O) (target : W → A) :
    Answerable see target ↔ ∀ x y, see x = see y → target x = target y := by
  constructor
  · rintro ⟨r,h⟩ x y same
    rw [← h x, ← h y, same]
  classical
  intro h
  let r (o : O) : A :=
    if k : ∃ w, see w = o then target (Classical.choose k) else Classical.choice (inferInstance : Nonempty A)
  refine ⟨r, ?_⟩
  intro w
  have k : ∃ x, see x = see w := ⟨w,rfl⟩
  simp only [r, dite_eq_left k]
  exact h _ _ (Classical.choose_spec k)

theorem pair_iff (see : W → O) (p : W → A) (q : W → B) :
    Answerable see (fun w => (p w, q w)) ↔ Answerable see p ∧ Answerable see q := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨⟨fun o => (r o).1, fun w => congrArg Prod.fst (h w)⟩,
           ⟨fun o => (r o).2, fun w => congrArg Prod.snd (h w)⟩⟩
  rintro ⟨⟨r,h⟩,⟨s,g⟩⟩
  exact ⟨fun o => (r o,s o), fun w => Prod.ext (h w) (g w)⟩

structure Forum (W O S M : Type) where
  received : W → O
  contribution : S → W → M

-- A channel records what scrutiny actually makes available. It can be
-- wholly uninformative. Permission alone does not force a diagnostic signal.
noncomputable def view (F : Forum W O S M) (allow : S → Prop) (w : W) :
    O × (S → Option M) := by
  classical
  exact (F.received w, fun i => if allow i then some (F.contribution i w) else none)

theorem same_view (F : Forum W O S M) (C : S → Prop) (x y : W) :
    view F C x = view F C y ↔ F.received x = F.received y ∧
      ∀ i, C i → F.contribution i x = F.contribution i y := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, ?_⟩
    intro i hi
    simpa [view, hi] using congrArg (fun z => z.2 i) h
  rintro ⟨base, rest⟩
  apply Prod.ext base
  funext i
  by_cases h : C i
  · simp [view, h, rest i h]
  · simp [view, h]

-- Every unresolved pair requiring different answers needs at least one
-- surviving contribution on which the investigator could tell it apart.
theorem discussion_iff [Nonempty A] (F : Forum W O S M) (C : S → Prop) (q : W → A) :
    Answerable (view F C) q ↔ ∀ x y, F.received x = F.received y → q x ≠ q y →
      ∃ s, C s ∧ F.contribution s x ≠ F.contribution s y := by
  rw [answer_iff]
  constructor
  · intro solved x y base diff
    apply Classical.byContradiction
    intro hn
    apply diff
    apply solved x y
    refine (same_view ..).mpr ⟨base, ?_⟩
    intro i ci
    exact Classical.byContradiction fun ne => hn ⟨i,ci,ne⟩
  intro cover x y same
  obtain ⟨base,rest⟩ := (same_view ..).mp same
  apply Classical.byContradiction
  intro diff
  obtain ⟨i,hi,ne⟩ := cover x y base diff
  exact ne (rest i hi)

-- Allowing more is weakly better for *any* criterion on acts, provided
-- old evidence remains available, ignoring additions is possible and
-- the act itself determines success.
theorem ignore_more (F : Forum W O S M) {C D : S → Prop}
    (more : ∀ i, C i → D i) (goal : (W → A) → Prop)
    (before : ∃ f : O × (S → Option M) → A, goal (fun w => f (view F C w))) :
    ∃ g : O × (S → Option M) → A, goal (fun w => g (view F D w)) := by
  classical
  obtain ⟨f,h⟩ := before
  let cut (o : O × (S → Option M)) := (o.1, fun i => if C i then o.2 i else none)
  have erases (w : W) : cut (view F D w) = view F C w := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    by_cases hi : C i
    · simp [view, cut, hi, more i hi]
    · simp [view, cut, hi]
  refine ⟨fun o => f (cut o), ?_⟩
  simp only [erases]
  exact h

-- A prohibition is harmless for every yes/no question exactly if each
-- suppressed distinction can be recovered from what remains.
theorem censorship_iff (F : Forum W O S M) (C : S → Prop) :
    (∀ q : W → Bool, Answerable (view F (fun _ => True)) q → Answerable (view F C) q) ↔
    ∀ x y, view F C x = view F C y →
      ∀ i, F.contribution i x = F.contribution i y := by
  constructor
  · classical
    intro safe x y same i
    let q : W → Bool := fun w => decide (F.contribution i w = F.contribution i x)
    have all : Answerable (view F (fun _ => True)) q := by
      apply (answer_iff ..).mpr
      intro w v eq
      have h := ((same_view ..).mp eq).2 i True.intro
      simp [q,h]
    have ok := (answer_iff ..).mp (safe q all) x y same
    simpa [q, eq_comm] using ok
  intro redundant q opened
  apply (answer_iff ..).mpr
  intro x y eq
  apply (answer_iff ..).mp opened
  exact (same_view ..).mpr ⟨((same_view ..).mp eq).1, fun i _ => redundant x y eq i⟩

-- Fallibility alone does not guarantee that a contrary bare assertion
-- will help. An independent check can discriminate when a slogan cannot.
def audit : Forum Bool Bool Unit Bool := ⟨fun _ => false, fun _ w => w⟩
def assertion : Forum Bool Bool Unit Bool := ⟨fun _ => false, fun _ _ => true⟩

theorem fallible :
    audit.received true ≠ true ∧
    ¬ Answerable (view audit (fun _ => False)) id ∧
    Answerable (view audit (fun _ => True)) id ∧
    ¬ Answerable (view assertion (fun _ => True)) id := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro h
    have := (discussion_iff ..).mp h false true rfl (by decide)
    simp at this
  · apply (discussion_iff ..).mpr
    intro x y _ diff
    exact ⟨(),True.intro,diff⟩
  intro h
  obtain ⟨i, _, diff⟩ := (discussion_iff ..).mp h false true rfl (by decide)
  exact diff rfl

-- Both reports make a mistaken claim at (true,true). Each supplies
-- the half of the record which the other misses.
abbrev Pair := Bool × Bool
def sides : Forum Pair Pair Unit Pair :=
  ⟨fun w => (w.1,false), fun _ w => (false,w.2)⟩

theorem partial_truth :
    sides.received (true,true) ≠ (true,true) ∧
    sides.contribution () (true,true) ≠ (true,true) ∧
    ¬ Answerable sides.received id ∧ ¬ Answerable (sides.contribution ()) id ∧
    Answerable (view sides (fun _ => True)) id := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (true,true) ≠ (true,false))
      ((answer_iff ..).mp h (true,true) (true,false) rfl)
  · intro h
    exact (by decide : (true,true) ≠ (false,true))
      ((answer_iff ..).mp h (true,true) (false,true) rfl)
  apply (answer_iff ..).mpr
  intro x y eq
  obtain ⟨left,right⟩ := (same_view ..).mp eq
  have a := congrArg Prod.fst left
  have b := congrArg Prod.snd (right () True.intro)
  exact Prod.ext a b

inductive Exercise where
  | objection
  | rehearsal
  | hardCase
open Exercise

def doctrine : Forum Pair Bool Exercise Bool :=
  ⟨fun _ => true, fun e w => match e with
                              | objection | rehearsal => w.1
                              | hardCase => w.2⟩

def understands (C : Exercise → Prop) : Prop :=
  Answerable (view doctrine C) (fun w => (true,w.1,w.2))

theorem dogma (C : Exercise → Prop) :
    Answerable (view doctrine C) (fun _ => true) ∧
    (understands C ↔ (C objection ∨ C rehearsal) ∧ C hardCase) := by
  refine ⟨⟨fun _ => true, fun _ => rfl⟩, ?_⟩
  unfold understands
  rw [discussion_iff]
  constructor
  · intro h
    obtain ⟨s, hs, why⟩ := h (true,false) (false,false) rfl (by decide)
    obtain ⟨t, ht, how⟩ := h (false,true) (false,false) rfl (by decide)
    constructor
    · cases s with
      | objection => exact .inl hs
      | rehearsal => exact .inr hs
      | hardCase => exact (why rfl).elim
    cases t with
    | objection | rehearsal => exact (how rfl).elim
    | hardCase => exact ht
  rintro ⟨why,how⟩ x y _ ne
  by_cases h : x.1 = y.1
  · refine ⟨hardCase, how, ?_⟩
    intro eq
    exact ne (Prod.ext rfl (Prod.ext h eq))
  rcases why with live | copy
  · exact ⟨objection,live,h⟩
  · exact ⟨rehearsal,copy,h⟩

theorem substitute :
    understands (fun s => s ≠ objection) ∧
    ¬ understands (fun s => s = objection) ∧ ¬ understands (fun _ => False) := by
  simp [fun c => (dogma c).2]

-- An external cost may depend on holding the public event itself.
-- The listener cannot remove this cost by ignoring what is said.
def hits (u v : Nat) (answer : Bool → Bool) : Nat :=
  (if answer false = false then u else 0) + (if answer true = true then v else 0)

theorem net_value (u v cost : Nat) :
    (∃ r : Bool → Bool, ∀ silent : Bool,
      hits u v (fun _ => silent) + cost < hits u v r) ↔
    cost < u ∧ cost < v := by
  constructor
  · rintro ⟨r,h⟩
    have a := h false
    have b := h true
    cases f : r false <;> cases g : r true <;> simp [hits,f,g] at a b <;> omega
  rintro ⟨a,b⟩
  refine ⟨id,?_⟩
  intro s
  cases s <;> simp [hits] <;> omega

theorem bystander_cost :
    Answerable (view audit (fun _ => True)) id ∧
    ∀ r, hits 9 1 r < hits 9 1 (fun _ => false) + 2 := by
  refine ⟨fallible.2.2.1, ?_⟩
  intro r
  cases f : r false <;> cases g : r true <;> simp [hits,f,g]

end Reconstruction

end Philosophy.Arguments.FreeSpeech
end
