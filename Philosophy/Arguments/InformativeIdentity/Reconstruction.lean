module

public import Std

/-!
# Frege — Informative identity

Can a report of someone’s belief change truth value when we switch between two names for Venus,
Morning Star and Evening Star?
-/

@[expose] public section
namespace Philosophy.Arguments.InformativeIdentity

/-! Two levels. Terms in a thought present objects by modes M. Mapping
    the modes to objects D yields the structure available on a direct
    reference account. Interpretations of predicates are held fixed. -/
namespace Reconstruction

variable {M D E : Type}

inductive Content (M : Type) where
  | same (x y : M)
  | has (quality : Nat) (x : M)
  | deny (p : Content M)
  | both (p q : Content M)

def render (f : M → D) : Content M → Content D
  | .same x y => .same (f x) (f y)
  | .has k x => .has k (f x)
  | .deny p => .deny (render f p)
  | .both p q => .both (render f p) (render f q)

def trueOf (test : Nat → D → Prop) : Content D → Prop
  | .same x y => x = y
  | .has k x => test k x
  | .deny p => ¬ trueOf test p
  | .both p q => trueOf test p ∧ trueOf test q

/-- A hole is 'none'. 'some m' keeps an occurrence of mode m fixed. -/
abbrev Context (M : Type) := Content (Option M)
def fill (c : Context M) (a : M) := render (fun x => x.getD a) c
def compareWith (a : M) : Context M := .same (some a) none

theorem render_twice (f : M → D) (g : D → E) (t : Content M) :
    render g (render f t) = render (g ∘ f) t := by
  induction t <;> simp_all [render]

theorem ordinary_structure (f : M → D) {a b : M} (co : f a = f b) (c : Context M) :
    render f (fill c a) = render f (fill c b) := by
  unfold fill
  rw [render_twice, render_twice]
  apply congrArg (fun h => render h c)
  funext x
  cases x
  · exact co
  · rfl

theorem ordinary_truth (f : M → D) (test : Nat → D → Prop) (a b : M) :
    (∀ c, trueOf test (render f (fill c a)) ↔ trueOf test (render f (fill c b))) ↔
    f a = f b := by
  constructor
  · exact fun h => (h (compareWith a)).mp rfl
  · exact fun co c => Iff.of_eq (congrArg (trueOf test) (ordinary_structure f co c))

/-! Each admitted hypothesis interprets *all* the modes together.
    The hypotheses represent ways an observer could identify presentations,
    not ways the denoted objects might cease to be identical. -/
abbrev State (M D : Type) := (M → D) → Prop
def accepts (test : Nat → D → Prop) (I : State M D) (t : Content M) :=
  ∀ h, I h → trueOf test (render h t)

def interchangeable (test : Nat → D → Prop) (I : State M D) (a b : M) :=
  ∀ c, accepts test I (fill c a) ↔ accepts test I (fill c b)

def learn (I : State M D) (a b : M) : State M D :=
  fun h => I h ∧ h a = h b

def sub (J I : State M D) := ∀ h, J h → I h

def informative (I : State M D) (a b : M) :=
  sub (learn I a b) I ∧ ¬ sub I (learn I a b)

theorem substitution (test : Nat → D → Prop) (I : State M D) (a b : M) :
    interchangeable test I a b ↔ ∀ h, I h → h a = h b := by
  constructor
  · intro s
    exact (s (compareWith a)).mp (fun _ _ => rfl)
  · intro same c
    constructor
    · intro accept h ih
      rw [← ordinary_structure h (same h ih) c]
      exact accept h ih
    · intro accept h ih
      rw [ordinary_structure h (same h ih) c]
      exact accept h ih

theorem update_iff (test : Nat → D → Prop) (I J : State M D) (a b : M) :
    sub J (learn I a b) ↔ sub J I ∧ interchangeable test J a b := by
  rw [substitution]
  exact ⟨fun h => ⟨fun f m => (h f m).1, fun f m => (h f m).2⟩,
    fun h f m => ⟨h.1 f m, h.2 f m⟩⟩

theorem information (test : Nat → D → Prop) (I : State M D) (a b : M) :
    informative I a b ↔ ¬ interchangeable test I a b := by
  have h := update_iff test I I a b
  constructor
  · exact fun z swap => z.2 (h.mpr ⟨fun _ => id, swap⟩)
  · exact fun no => ⟨fun _ x => x.1, fun inc => no (h.mp inc).2⟩

theorem discovery {actual : M → D} {I : State M D} {a b : M}
    (admitted : I actual) (co : actual a = actual b) (test : Nat → D → Prop)
    (news : informative I a b) :
    a ≠ b ∧ learn I a b actual ∧ interchangeable test (learn I a b) a b ∧
    accepts test I (.same a a) ∧ ¬ accepts test I (.same a b) ∧
    accepts test (learn I a b) (.same a b) := by
  have ignorance : ¬ accepts test I (.same a b) :=
    fun h => news.2 (fun f hf => ⟨hf, h f hf⟩)
  refine ⟨?_, ⟨admitted, co⟩, (substitution test _ _ _).mpr (fun _ h => h.2),
    fun _ _ => rfl, ignorance, fun _ h => h.2⟩
  rintro rfl
  exact ignorance (fun _ _ => rfl)

/-! Competing report semantics. A direct report of a structured proposition
    is true if it is accepted via at least one way of representing it. -/
def direct (test : Nat → D → Prop) (actual : M → D) (I : State M D) (q : Content D) :=
  ∃ t, render actual t = q ∧ accepts test I t

theorem direct_substitution (test : Nat → D → Prop) (actual : M → D)
    (I : State M D) {a b : M} (co : actual a = actual b) (c : Context M) :
    direct test actual I (render actual (fill c a)) ↔
    direct test actual I (render actual (fill c b)) :=
  Iff.of_eq (congrArg (direct test actual I) (ordinary_structure actual co c))

theorem least_direct (test : Nat → D → Prop) (actual : M → D) (I : State M D)
    (report : Content D → Prop) :
    (∀ t, accepts test I t → report (render actual t)) ↔
    (∀ q, direct test actual I q → report q) := by
  constructor
  · rintro h q ⟨t, rfl, yes⟩
    exact h t yes
  · exact fun h t yes => h _ ⟨t, rfl, yes⟩

theorem refine_rendering {f : M → D} {g : M → E}
    (refineEq : ∀ a b, f a = f b → g a = g b) (t u : Content M)
    (same : render f t = render f u) : render g t = render g u := by
  induction t generalizing u with
  | same a b =>
    cases u <;> simp only [render, Content.same.injEq, reduceCtorEq] at same ⊢
    exact ⟨refineEq _ _ same.1, refineEq _ _ same.2⟩
  | has k a =>
    cases u <;> simp only [render, Content.has.injEq, reduceCtorEq] at same ⊢
    exact ⟨same.1, refineEq _ _ same.2⟩
  | deny p ih =>
    cases u <;> simp only [render, Content.deny.injEq, reduceCtorEq] at same ⊢
    exact ih _ same
  | both p q left right =>
    cases u <;> simp only [render, Content.both.injEq, reduceCtorEq] at same ⊢
    exact ⟨left _ same.1, right _ same.2⟩

/-- Agreement on all reports is equivalent to having already exhausted
    every true identity as a possible source of information. -/
theorem agreement (test : Nat → D → Prop) (actual : M → D) (I : State M D) :
    (∀ t, accepts test I t ↔ direct test actual I (render actual t)) ↔
    ∀ a b, actual a = actual b → ∀ h, I h → h a = h b := by
  constructor
  · intro h a b co
    apply (h (.same a b)).mpr
    exact ⟨.same a a, by simp [render, co], fun _ _ => rfl⟩
  · intro all t
    refine ⟨fun ht => ⟨t, rfl, ht⟩, ?_⟩
    rintro ⟨u, eq, yes⟩ h ih
    rw [← refine_rendering (g := h) (fun a b e => all a b e h ih) u t eq]
    exact yes h ih

/-- This also rules out every other report rule that depends only
    on the directly expressed proposition and agrees on every thought. -/
theorem factorization (test : Nat → D → Prop) (actual : M → D) (I : State M D) :
    (∃ R : Content D → Prop, ∀ t, accepts test I t ↔ R (render actual t)) ↔
    ∀ a b, actual a = actual b → ¬ informative I a b := by
  constructor
  · rintro ⟨R, factors⟩ a b co news
    apply (information test I a b).mp news
    intro c
    rw [factors, factors, ordinary_structure actual co c]
  · intro settled
    refine ⟨direct test actual I, (agreement test actual I).mpr ?_⟩
    intro a b co
    exact (substitution test I a b).mp
      (Classical.byContradiction (fun n => settled a b co ((information test I a b).mpr n)))

/-! Without comparisons against a fixed mode, unary tests alone only
    recover the separate ranges of the hypotheses for each presentation. -/
def possible (I : State M D) (a : M) (x : D) := ∃ h, I h ∧ h a = x
def unary (I : State M D) (a : M) (P : D → Prop) := ∀ h, I h → P (h a)

theorem unary_criterion (I : State M D) (a b : M) :
    (∀ P, unary I a P → unary I b P) ↔ ∀ x, possible I b x → possible I a x := by
  constructor
  · rintro h x ⟨g, hg, rfl⟩
    exact h (possible I a) (fun f hf => ⟨f, hf, rfl⟩) g hg
  · intro h P known g hg
    obtain ⟨f, hf, eq⟩ := h _ ⟨g, hg, rfl⟩
    rw [← eq]
    exact known f hf

inductive Mode where
  | morning | evening

inductive Object where
  | venus | lamp

open Mode Object

def actual : Mode → Object := fun _ => venus
def mistake : Mode → Object
  | .morning => venus
  | .evening => lamp

def sunlight : Nat → Object → Prop := fun _ o => o = venus
def prior : State Mode Object := fun h => h morning = venus
def lit (a : Mode) : Content Mode := .has 0 a

theorem venus_test :
    prior actual ∧
    render actual (lit morning) = render actual (lit evening) ∧
    informative prior morning evening ∧
    accepts sunlight prior (lit morning) ∧ ¬ accepts sunlight prior (lit evening) ∧
    direct sunlight actual prior (render actual (lit evening)) ∧
    accepts sunlight (learn prior morning evening) (lit evening) := by
  have knows : accepts sunlight prior (lit morning) := fun _ h => h
  refine ⟨rfl, rfl, ⟨fun _ h => h.1, ?_⟩, knows, ?_, ⟨lit morning, rfl, knows⟩, ?_⟩
  · intro h
    have e : venus = lamp := (h mistake rfl).2
    contradiction
  · intro h
    have e : lamp = venus := h mistake rfl
    contradiction
  · intro h admitted
    exact admitted.2.symm.trans admitted.1

theorem familiar :
    morning ≠ evening ∧ actual morning = actual evening ∧
    ¬ informative (learn prior morning evening) morning evening := by
  refine ⟨by intro h; contradiction, rfl, fun h => h.2 ?_⟩
  exact fun _ f => ⟨f, f.2⟩

def unsure : State Mode Object := fun _ => True

theorem unary_blind :
    unsure actual ∧ informative unsure morning evening ∧
    (∀ P, unary unsure morning P ↔ unary unsure evening P) := by
  refine ⟨trivial, ⟨fun _ h => h.1, ?_⟩, ?_⟩
  · intro h
    have e : venus = lamp := (h mistake trivial).2
    contradiction
  · have any (a b : Mode) := (unary_criterion unsure a b).mpr
      (fun x _ => ⟨fun _ => x, trivial, rfl⟩)
    exact fun P => ⟨any _ _ P, any _ _ P⟩

end Reconstruction

end Philosophy.Arguments.InformativeIdentity
end
