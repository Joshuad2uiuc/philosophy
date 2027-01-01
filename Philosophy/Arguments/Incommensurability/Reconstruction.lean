module

public import Std

/-!
# Kuhn — Scientific incommensurability

If the old and new planet categories cannot both fit one hierarchy, can the new vocabulary
still express the old reports?
-/

@[expose] public section
namespace Philosophy.Arguments.Incommensurability

namespace Reconstruction

/- A common domain of cases is supplied to the comparison. The first
   test concerns admitting kinds to ONE taxonomy. It applies only to a
   family for which overlap without inclusion is prohibited. -/

variable {X A B : Type}
abbrev Kind (X : Type) := X → Prop
abbrev Lexicon (A X : Type) := A → Kind X

def Crossing (p q : Kind X) :=
  (∃ x, p x ∧ q x) ∧ (∃ y, p y ∧ ¬ q y) ∧ (∃ z, q z ∧ ¬ p z)

def Taxonomy (k : Lexicon A X) := ∀ a b, ¬ Crossing (k a) (k b)
def Common (s : Lexicon A X) (t : Lexicon B X) (keep : A → Prop) :=
  ∃ allowed : Kind X → Prop,
    (∀ p q, allowed p → allowed q → ¬ Crossing p q) ∧
    (∀ a, keep a → allowed (s a)) ∧ (∀ b, allowed (t b))

def Safe (s : Lexicon A X) (t : Lexicon B X) (a : A) :=
  ∀ b, ¬ Crossing (s a) (t b)

variable {s : Lexicon A X} {t : Lexicon B X} {p q : Kind X}

theorem crossing_symm (h : Crossing p q) : Crossing q p := by
  obtain ⟨⟨x, px, qx⟩, left, right⟩ := h
  exact ⟨⟨x, qx, px⟩, right, left⟩

theorem nested_iff : ¬ Crossing p q ↔
    (∀ x, p x → ¬ q x) ∨ (∀ x, p x → q x) ∨ (∀ x, q x → p x) := by
  constructor
  · intro ban
    by_cases meet : ∃ x, p x ∧ q x
    · by_cases extra : ∃ y, p y ∧ ¬ q y
      · exact .inr (.inr (fun z qz => Classical.byContradiction fun nz =>
          ban ⟨meet, extra, z, qz, nz⟩))
      · exact .inr (.inl (fun y py => Classical.byContradiction fun ny =>
          extra ⟨y, py, ny⟩))
    · exact .inl (fun x px qx => meet ⟨x, px, qx⟩)
  · rintro cases' ⟨⟨x, a, b⟩, ⟨y, c, d⟩, ⟨z, e, f⟩⟩
    exact cases'.elim (fun h => h x a b)
      (fun g => g.elim (fun h => d (h y c)) (fun h => f (h z e)))

theorem largest_fragment (left : Taxonomy s) (right : Taxonomy t) (keep : A → Prop) :
    Common s t keep ↔ ∀ a, keep a → Safe s t a := by
  constructor
  · rintro ⟨_, tax, old, new⟩ a ha b
    exact tax _ _ (old a ha) (new b)
  · intro safe
    let allowed : Kind X → Prop :=
      fun p => (∃ a, keep a ∧ s a = p) ∨ (∃ b, t b = p)
    refine ⟨allowed, ?_, fun a h => .inl ⟨a, h, rfl⟩, fun b => .inr ⟨b, rfl⟩⟩
    rintro _ _ (⟨a, ha, rfl⟩ | ⟨b, rfl⟩) (⟨c, hc, rfl⟩ | ⟨d, rfl⟩)
    · exact left a c
    · exact safe a ha d
    · exact fun h => safe c hc b (crossing_symm h)
    · exact right b d

/- The rival test permits systematic substitution of finite phrases,
   asking for the truth value at each case to be preserved. -/

inductive Phrase (A : Type) where
  | top
  | atom (a : A)
  | neg (p : Phrase A)
  | conj (p q : Phrase A)

open Phrase

def read (s : Lexicon A X) : Phrase A → Kind X
  | top, _ => True
  | atom a, x => s a x
  | neg p, x => ¬ read s p x
  | conj p q, x => read s p x ∧ read s q x

def either (p q : Phrase A) := neg (conj (neg p) (neg q))

theorem either_iff (p q : Phrase A) (x : X) :
    read s (either p q) x ↔ read s p x ∨ read s q x := by
  simp only [either, read]
  classical
  grind

def Uses : Phrase A → List A
  | top => []
  | atom a => [a]
  | neg p => Uses p
  | conj p q => Uses p ++ Uses q

def Agree (t : Lexicon B X) (fs : List B) (x y : X) :=
  ∀ b, b ∈ fs → (t b x ↔ t b y)

theorem preserved (r : Phrase B) {x y : X} (h : Agree t (Uses r) x y) :
    read t r x ↔ read t r y := by
  induction r with
  | top => exact Iff.rfl
  | atom b => exact h b (.head _)
  | neg p i => exact not_congr (i h)
  | conj p q i j =>
    exact and_congr (i (fun b hb => h b (List.mem_append_left _ hb)))
      (j (fun b hb => h b (List.mem_append_right _ hb)))

/-- Reconstruct a phrase by successive binary tests. The region D
    accumulates the answers so far. No bound on the domain is imposed. -/
theorem build_phrase (fs : List B) (D : Kind X)
    (h : ∀ x y, D x → D y → Agree t fs x y → (p x ↔ p y)) :
    ∃ r : Phrase B, ∀ x, D x → (read t r x ↔ p x) := by
  induction fs generalizing D with
  | nil =>
    by_cases existsYes : ∃ x, D x ∧ p x
    · obtain ⟨x, dx, px⟩ := existsYes
      exact ⟨top, fun y dy => ⟨fun _ =>
        (h x y dx dy (by simp [Agree])).mp px, fun _ => True.intro⟩⟩
    · exact ⟨neg top, fun x dx => ⟨fun no => False.elim (no True.intro),
        fun px _ => existsYes ⟨x, dx, px⟩⟩⟩
  | cons b bs i =>
    have next (x y : X) (dx : D x) (dy : D y) (e : t b x ↔ t b y)
        (a : Agree t bs x y) : p x ↔ p y := by
      apply h x y dx dy
      intro c mem
      rcases List.mem_cons.mp mem with rfl | v
      · exact e
      · exact a c v
    obtain ⟨yes, good⟩ := i (fun x => D x ∧ t b x)
      (fun x y hx hy => next x y hx.1 hy.1 ⟨fun _ => hy.2, fun _ => hx.2⟩)
    obtain ⟨no, bad⟩ := i (fun x => D x ∧ ¬ t b x)
      (fun x y hx hy => next x y hx.1 hy.1
        ⟨fun z => False.elim (hx.2 z), fun z => False.elim (hy.2 z)⟩)
    refine ⟨either (conj (atom b) yes) (conj (neg (atom b)) no), ?_⟩
    intro x dx
    rw [either_iff]
    by_cases correct : t b x
    · simp only [read, correct, good x ⟨dx, correct⟩, true_and, not_true, false_and, or_false]
    · simp only [read, correct, bad x ⟨dx, correct⟩, false_and, not_false_eq_true,
        true_and, false_or]

def render (f : A → Phrase B) : Phrase A → Phrase B
  | top => top
  | atom a => f a
  | neg p => neg (render f p)
  | conj p q => conj (render f p) (render f q)

def Faithful (s : Lexicon A X) (t : Lexicon B X) (f : A → Phrase B) :=
  ∀ r x, read s r x ↔ read t (render f r) x

theorem compositional {f : A → Phrase B}
    (h : ∀ a x, s a x ↔ read t (f a) x) : Faithful s t f := by
  intro r x
  induction r with
  | top => exact Iff.rfl
  | atom a => exact h a x
  | neg p i => exact not_congr i
  | conj p q i j => exact and_congr i j

theorem translation_iff :
    (∃ f, Faithful s t f) ↔
    ∀ a, ∃ fs : List B, ∀ x y, Agree t fs x y → (s a x ↔ s a y) := by
  constructor
  · rintro ⟨f, faithful⟩ a
    exact ⟨Uses (f a), fun x y e => (faithful (atom a) x).trans
      ((preserved (f a) e).trans (faithful (atom a) y).symm)⟩
  · intro finite
    have available (a : A) : ∃ r, ∀ x, s a x ↔ read t r x := by
      obtain ⟨fs, enough⟩ := finite a
      obtain ⟨r, h⟩ := build_phrase (t := t) (p := s a) fs (fun _ => True)
        (fun x y _ _ => enough x y)
      exact ⟨r, fun x => (h x True.intro).symm⟩
    exact ⟨fun a => Classical.choose (available a),
      compositional (fun a => Classical.choose_spec (available a))⟩

theorem obstruction (a : A) (x y : X) (same : ∀ b, t b x ↔ t b y)
    (different : s a x) (opposite : ¬ s a y) : ¬ ∃ f, Faithful s t f := by
  intro translatable
  obtain ⟨fs, enough⟩ := translation_iff.mp translatable a
  exact opposite ((enough x y (fun b _ => same b)).mp different)

/- Ptolemaic and Copernican planet in a six-body sample. Singleton
   predicates model names available for use in descriptions. -/
inductive Sky where | sun | moon | earth | mars | jupiter | sirius
inductive Name where | solar | lunar | stellar
open Sky Name

def designates : Name → Sky
  | solar => sun
  | lunar => moon
  | stellar => sirius

def expanded : Option Name → Sky
  | none => earth
  | some a => designates a

def oldPlanet : Kind Sky
  | sun | moon | mars | jupiter => True
  | earth | sirius => False

def newPlanet : Kind Sky
  | earth | mars | jupiter => True
  | sun | moon | sirius => False

def withNames (planet : Kind X) (name : A → X) : Lexicon (Option A) X
  | none => planet
  | some a => fun x => x = name a

theorem singleton_safe (a : X) (p : Kind X) :
    ¬ Crossing (fun x => x = a) p := by
  rintro ⟨⟨x, rfl, px⟩, ⟨y, rfl, ny⟩, _⟩
  exact ny px

theorem named_taxonomy (planet : Kind X) (name : A → X) :
    Taxonomy (withNames planet name) := by
  intro a b
  cases a with
  | some n => exact singleton_safe (name n) _
  | none =>
    cases b with
    | none => exact nested_iff.mpr (.inr (.inl (fun _ h => h)))
    | some n => exact fun h => singleton_safe (name n) _ (crossing_symm h)

def old := withNames oldPlanet designates
def modern := withNames newPlanet designates
def rich := withNames newPlanet expanded

theorem overlap : Crossing oldPlanet newPlanet :=
  ⟨⟨mars, True.intro, True.intro⟩, ⟨sun, True.intro, fun h => h⟩,
    ⟨earth, True.intro, fun h => h⟩⟩

theorem local_loss (names : B → Sky) (keep : Option Name → Prop) :
    Common old (withNames newPlanet names) keep ↔ ¬ keep none := by
  unfold old
  rw [largest_fragment (named_taxonomy _ _) (named_taxonomy _ _)]
  constructor
  · exact fun h accepted => h none accepted none overlap
  · intro no a accepted b
    cases a with
    | none => exact False.elim (no accepted)
    | some n => exact singleton_safe (designates n) _

theorem shared_language :
    Faithful (fun n : Name => old (some n)) (fun n => modern (some n)) atom :=
  compositional (fun _ _ => Iff.rfl)

theorem poor_vocabulary : ¬ ∃ f, Faithful old modern f := by
  apply obstruction none mars earth _ True.intro (fun h => h)
  intro b
  cases b with
  | none => exact Iff.rfl
  | some n => cases n <;> simp [modern, withNames, designates]

/-- In this sample, deleting the three named objects picks out precisely
    the new planets. This direction requires no new name. -/
def backward : Option Name → Phrase (Option Name)
  | some n => atom (some n)
  | none => neg (either (atom (some solar))
      (either (atom (some lunar)) (atom (some stellar))))

theorem reverse_works : Faithful modern old backward := by
  apply compositional
  intro b x
  cases b with
  | some => exact Iff.rfl
  | none =>
    cases x <;> simp [backward, read, either, old, modern, withNames, newPlanet, designates]

def forward : Option Name → Phrase (Option (Option Name))
  | some n => atom (some (some n))
  | none =>
    either (conj (atom none) (neg (atom (some none))))
      (either (atom (some (some solar))) (atom (some (some lunar))))

theorem paraphrase : Faithful old rich forward := by
  apply compositional
  intro b x
  cases b with
  | some => exact Iff.rfl
  | none =>
    cases x <;> simp [forward, read, either, old, rich, withNames, expanded,
      newPlanet, oldPlanet, designates]

theorem rival :
    Faithful old rich forward ∧ ¬ Common old rich (fun _ => True) ∧
    Common old rich (fun a => a ≠ none) :=
  ⟨paraphrase, fun h => (local_loss expanded _).mp h True.intro,
    (local_loss expanded _).mpr (fun h => h rfl)⟩

/- Exactly which old reports survive in the smaller vocabulary? Treat
   Earth temporarily as Mars. This can alter only the disputed answer. -/
def proxy : Sky → Sky
  | earth => mars
  | x => x

def approximate : Option Name → Phrase (Option Name)
  | none => either (atom none) (either (atom (some solar)) (atom (some lunar)))
  | some n => atom (some n)

theorem proxy_claim (r : Phrase (Option Name)) (x : Sky) :
    read old r (proxy x) ↔ read modern (render approximate r) x := by
  induction r with
  | top => exact Iff.rfl
  | atom b =>
    cases b with
    | none =>
      cases x <;> simp [render, read, approximate, either, proxy, modern, old,
        withNames, designates, oldPlanet, newPlanet]
    | some n =>
      cases x <;> cases n <;> simp [render, read, approximate, proxy, modern, old,
        withNames, designates]
  | neg _ ih => exact not_congr ih
  | conj _ _ i j => exact and_congr i j

theorem partial_iff (r : Phrase (Option Name)) :
    (∃ q, ∀ x, read old r x ↔ read modern q x) ↔
      (read old r mars ↔ read old r earth) := by
  constructor
  · rintro ⟨q, good⟩
    have same : Agree modern (Uses q) mars earth := by
      intro b _
      cases b with
      | none => exact Iff.rfl
      | some n => cases n <;> simp [modern, withNames, designates]
    exact (good mars).trans ((preserved q same).trans (good earth).symm)
  · intro condition
    refine ⟨render approximate r, fun x => ?_⟩
    apply Iff.trans _ (proxy_claim r x)
    cases x <;> first | exact Iff.rfl | exact condition.symm

end Reconstruction

end Philosophy.Arguments.Incommensurability
end
