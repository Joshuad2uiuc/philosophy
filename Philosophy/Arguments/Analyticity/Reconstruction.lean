module

public import Std

/-!
# Quine — The attack on analyticity

Can substitution tell us which words are synonymous, or must the designer of a language first
specify which meanings go together?
-/

@[expose] public section
namespace Philosophy.Arguments.Analyticity

/-! Quine's two substitution tests. Terms name unary predicates.
    The hole can occur repeatedly alongside fixed occurrences of names. -/
namespace Reconstruction

abbrev Reading (T D : Type) := T → D → Prop
abbrev RangeOf (T D : Type) := Reading T D → Prop
abbrev Rel (T : Type) := T → T → Prop

inductive Context (T : Type) where
  | hole (i : Nat)
  | fixed (t : T) (i : Nat)
  | neg (p : Context T)
  | both (p q : Context T)
  | equi (p q : Context T)
  | all (i : Nat) (p : Context T)
  | must (p : Context T)

variable {T D : Type} {x y : T} {A : RangeOf T D} {v : Reading T D}

def put (ρ : Nat → D) (i : Nat) (d : D) : Nat → D :=
  fun j => if j = i then d else ρ j

def eval (A : RangeOf T D) (x : T) : Context T → Reading T D → (Nat → D) → Prop
  | .hole i, v, ρ => v x (ρ i)
  | .fixed t i, v, ρ => v t (ρ i)
  | .neg p, v, ρ => ¬ eval A x p v ρ
  | .both p q, v, ρ => eval A x p v ρ ∧ eval A x q v ρ
  | .equi p q, v, ρ => (eval A x p v ρ ↔ eval A x q v ρ)
  | .all i p, v, ρ => ∀ d, eval A x p v (put ρ i d)
  | .must p, _, ρ => ∀ u, A u → eval A x p u ρ

def Plain : Context T → Prop
  | .hole _ | .fixed _ _ => True
  | .neg p | .all _ p => Plain p
  | .both p q | .equi p q => Plain p ∧ Plain q
  | .must _ => False

def Agree (v : Reading T D) (x y : T) : Prop := ∀ d, v x d ↔ v y d
def AnalyticEq (A : RangeOf T D) (x y : T) : Prop := ∀ u, A u → Agree u x y

def Substitute (A : RangeOf T D) (v : Reading T D)
    (allowed : Context T → Prop) (x y : T) : Prop :=
  ∀ c, allowed c → ∀ ρ, eval A x c v ρ ↔ eval A y c v ρ

theorem plain_congruence (A : RangeOf T D) (h : Agree v x y)
    (c : Context T) (plain : Plain c) (ρ : Nat → D) :
    eval A x c v ρ ↔ eval A y c v ρ := by
  induction c generalizing ρ with
  | hole i => exact h (ρ i)
  | fixed _ _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih plain ρ)
  | both _ _ ih jh => exact and_congr (ih plain.1 ρ) (jh plain.2 ρ)
  | equi _ _ ih jh => exact iff_congr (ih plain.1 ρ) (jh plain.2 ρ)
  | all i _ ih => exact forall_congr' (fun d => ih plain (put ρ i d))
  | must _ _ => exact False.elim plain

theorem extensional (A : RangeOf T D) (v : Reading T D) (x y : T) :
    Substitute A v Plain x y ↔ Agree v x y := by
  refine ⟨fun h d => ?_, fun h => plain_congruence A h⟩
  exact h (.hole 0) True.intro (fun _ => d)

theorem rich_congruence (h : AnalyticEq A x y) (c : Context T)
    (hv : A v) (ρ : Nat → D) :
    eval A x c v ρ ↔ eval A y c v ρ := by
  induction c generalizing v ρ with
  | hole i => exact h v hv (ρ i)
  | fixed _ _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih hv ρ)
  | both _ _ ih jh => exact and_congr (ih hv ρ) (jh hv ρ)
  | equi _ _ ih jh => exact iff_congr (ih hv ρ) (jh hv ρ)
  | all i _ ih => exact forall_congr' (fun d => ih hv (put ρ i d))
  | must _ ih => exact forall_congr' (fun u => forall_congr' (fun hu => ih hu ρ))

/-- Hold the first occurrence fixed, and replace just the second.
    These instances are Quine's (4) and (5). -/
def test (x : T) : Context T := .must (.all 0 (.equi (.fixed x 0) (.hole 0)))

theorem test_meaning (A : RangeOf T D) (v : Reading T D) (x y : T) (ρ : Nat → D) :
    eval A y (test x) v ρ ↔ AnalyticEq A x y := by
  simp only [test, eval, put, ite_true, AnalyticEq, Agree]

theorem rich (hv : A v) (x y : T) :
    Substitute A v (fun _ => True) x y ↔ AnalyticEq A x y := by
  constructor
  · intro swap u hu d
    let ρ := fun _ : Nat => d
    have self : eval A x (test x) v ρ := (test_meaning ..).mpr (fun _ _ _ => Iff.rfl)
    exact (test_meaning ..).mp ((swap (test x) True.intro ρ).mp self) u hu d
  · exact fun h c _ ρ => rich_congruence h c hv ρ

/-! Start with any proposed synonym relation. Generate interpretations by
    requiring synonyms to agree, then read synonymy back by substitution. -/

def Respects (s : Rel T) (v : Reading T D) : Prop :=
  ∀ a b, s a b → Agree v a b

def Again (s : Rel T) (v : Reading T D) : Rel T :=
  Substitute (Respects s) v (fun _ => True)

/-- Equating predicates imposes exactly the consequences of reflexive,
    symmetric and transitive closure. -/
inductive Path (s : Rel T) : Rel T where
  | id (x : T) : Path s x x
  | step {x y : T} : s x y → Path s x y
  | turn {x y : T} : Path s x y → Path s y x
  | join {x y z : T} : Path s x y → Path s y z → Path s x z

theorem sound {s : Rel T} (h : Path s x y) (hv : Respects s v) :
    Agree v x y := by
  induction h with
  | id => exact fun _ => Iff.rfl
  | step e => exact hv _ _ e
  | turn _ ih => exact fun d => (ih d).symm
  | join _ _ i j => exact fun d => (i d).trans (j d)

theorem closure [Nonempty D] {s : Rel T} (hv : Respects s v) (x y : T) :
    Again s v x y ↔ Path s x y := by
  unfold Again
  rw [rich hv]
  constructor
  · intro h
    let marked : Reading T D := fun t _ => Path s x t
    have hm : Respects s marked := fun _ _ hab _ =>
      ⟨fun p => .join p (.step hab), fun p => .join p (.turn (.step hab))⟩
    obtain ⟨d⟩ := ‹Nonempty D›
    exact (h marked hm d).mp (.id x)
  · exact fun path _ hu => sound path hu

theorem round_trip [Nonempty D] {s : Rel T} (eq : Equivalence s) (hv : Respects s v)
    (x y : T) : Again s v x y ↔ s x y := by
  rw [closure hv]
  refine ⟨fun path => ?_, Path.step⟩
  induction path with
  | id => exact eq.refl _
  | step h => exact h
  | turn _ ih => exact eq.symm ih
  | join _ _ i j => exact eq.trans i j

theorem agreement_equivalence (v : Reading T D) : Equivalence (Agree v) :=
  ⟨fun _ _ => Iff.rfl, fun h d => (h d).symm, fun h k d => (h d).trans (k d)⟩

def Stable (v : Reading T D) (s : Rel T) : Prop :=
  Respects s v ∧ ∀ a b, Again s v a b ↔ s a b

theorem stable_iff [Nonempty D] (v : Reading T D) (s : Rel T) :
    Stable v s ↔ Respects s v ∧ Equivalence s := by
  constructor
  · rintro ⟨hv,h⟩
    have to : ∀ {a b}, Path s a b → s a b :=
      fun {a b} p => (h a b).mp ((closure hv a b).mpr p)
    exact ⟨hv, fun a => to (.id a), fun k => to (.turn (.step k)),
      fun k m => to (.join (.step k) (.step m))⟩
  · exact fun ⟨hv,eq⟩ => ⟨hv, round_trip eq hv⟩

/-- The procedure has a unique answer precisely in the absence of a
    distinct coextensive pair. It cannot choose an answer for such a pair. -/
theorem unique_iff [Nonempty D] (v : Reading T D) :
    (∀ s t, Stable v s → Stable v t → ∀ x y, s x y ↔ t x y) ↔
      ∀ x y, Agree v x y → x = y := by
  constructor
  · intro h x y same
    have lo : Stable v Eq := (stable_iff ..).mpr
      ⟨fun _ _ e => e ▸ (agreement_equivalence v).refl _,
        ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
    have hi : Stable v (Agree v) := (stable_iff ..).mpr
      ⟨fun _ _ e => e, agreement_equivalence v⟩
    exact (h Eq _ lo hi x y).mpr same
  · intro separate s t hs ht x y
    have reflS := ((stable_iff ..).mp hs).2.refl
    have reflT := ((stable_iff ..).mp ht).2.refl
    constructor
    · intro h
      exact (separate _ _ (hs.1 _ _ h)) ▸ reflT x
    · intro h
      exact (separate _ _ (ht.1 _ _ h)) ▸ reflS x

/-! Carnap's incompatibility postulate versus full identification.
    U abbreviates the predicate 'unmarried man'. -/
namespace Lexicon
inductive Word where
  | man | married | U | bachelor | heart | kidney
  deriving DecidableEq
open Word
abbrev World := Reading Word Bool
def unpack (v : World) : Prop :=
  ∀ d, v U d ↔ v man d ∧ ¬ v married d
def incompatible (v : World) : Prop :=
  ∀ d, ¬ (v bachelor d ∧ v married d)
def postulate (v : World) := unpack v ∧ incompatible v
def definitionOfB (v : World) := unpack v ∧ Agree v bachelor U

def actual : World
  | man, _ => True
  | married, x => x = false
  | _, x => x = true

theorem fits : definitionOfB actual := by
  refine ⟨fun d => ?_, fun _ => Iff.rfl⟩
  cases d <;> simp [actual]

theorem definitional {v : World} (h : definitionOfB v) : postulate v := by
  refine ⟨h.1, fun d k => ?_⟩
  exact ((h.1 d).mp ((h.2 d).mp k.1)).2 k.2

def unmated : Context Word := .all 0 (.neg (.both (.hole 0) (.fixed married 0)))

/-- With U expanded, the first sentence holds under arbitrary assignments
    of the remaining terms. The second needs a further restriction. -/
theorem first_pair (ρ : Nat → Bool) :
    (∀ v, unpack v → eval unpack U unmated v ρ) ∧
    (∃ v, unpack v ∧ ¬ eval unpack bachelor unmated v ρ) ∧
    (∀ v, definitionOfB v → eval unpack bachelor unmated v ρ) := by
  have universal : ∀ v, unpack v → eval unpack U unmated v ρ :=
    fun _ h d pair => ((h (put ρ 0 d 0)).mp pair.1).2 pair.2
  let u : World := fun t d => t = bachelor ∨ actual t d
  have hu : unpack u := by
    intro d
    cases d <;> simp [u, actual]
  refine ⟨universal, ⟨u,hu,?_⟩, ?_⟩
  · intro h
    exact h false ⟨.inl rfl, .inr rfl⟩
  · intro v hv
    have swap := (extensional unpack v bachelor U).mpr hv.2
    exact (swap unmated ⟨True.intro,True.intro⟩ ρ).mpr (universal v hv.1)

theorem accidental :
    Substitute definitionOfB actual Plain heart kidney ∧
    ¬ Substitute definitionOfB actual (fun _ => True) heart kidney ∧
    Substitute definitionOfB actual (fun _ => True) bachelor U := by
  refine ⟨(extensional ..).mpr (fun _ => Iff.rfl), ?_, (rich fits ..).mpr (fun _ h => h.2)⟩
  let alt : World := fun t d => t ≠ kidney ∧ actual t d
  have ha : definitionOfB alt := by
    constructor
    · intro d
      cases d <;> simp [alt, actual]
    · intro d
      simp [alt, actual]
  exact fun swap => (((rich fits ..).mp swap alt ha true).mp ⟨by decide,rfl⟩).1 rfl

theorem weak_rule :
    postulate actual ∧ incompatible actual ∧
    (∀ v, postulate v → incompatible v) ∧
    ¬ AnalyticEq postulate bachelor U := by
  let alt : World := fun t d => t ≠ bachelor ∧ actual t d
  have hp : postulate alt := by
    refine ⟨?_, fun _ h => h.1.1 rfl⟩
    intro d
    cases d <;> simp [alt, actual]
  exact ⟨definitional fits, (definitional fits).2, fun _ h => h.2,
    fun h => ((h alt hp true).mpr ⟨by decide,rfl⟩).1 rfl⟩
end Lexicon
end Reconstruction

end Philosophy.Arguments.Analyticity
end
