module

public import Std

/-!
# Quine — Inscrutability of reference

If one gesture points to a rabbit’s ear and another to its tail, can two different translations
justify counting just one?
-/

@[expose] public section
namespace Philosophy.Arguments.Inscrutability

/-! A language of prompts. Free variables may record particular ostensions.
    Both binders put the bound individual at index zero and shift the rest. -/
namespace Reconstruction

variable {D E : Type}

inductive Formula where
  | kind (p x : Nat)
  | relation (r x y : Nat)
  | same (x y : Nat)
  | deny (p : Formula)
  | both (p q : Formula)
  | someOne (p : Formula)
  | atLeast (k : Nat) (p : Formula)

structure Manual (D : Type) where
  kind : Nat → D → Prop
  relation : Nat → D → D → Prop
  same : D → D → Prop

abbrev Assignment (D : Type) := Nat → D

def bind (x : D) (ρ : Assignment D) : Assignment D
  | 0 => x
  | n + 1 => ρ n

def eval (m : Manual D) (ρ : Assignment D) : Formula → Prop
  | .kind p x => m.kind p (ρ x)
  | .relation r x y => m.relation r (ρ x) (ρ y)
  | .same x y => m.same (ρ x) (ρ y)
  | .deny p => ¬ eval m ρ p
  | .both p q => eval m ρ p ∧ eval m ρ q
  | .someOne p => ∃ x, eval m (bind x ρ) p
  | .atLeast k p => ∃ f : Fin k → D,
      (∀ i, eval m (bind (f i) ρ) p) ∧
      (∀ i j, m.same (f i) (f j) → i = j)

/-- Map each new representative to the old object it represents. -/
def Covers (g : E → D) := ∀ x, ∃ y, g y = x
def Injective (g : E → D) := ∀ x y, g x = g y → x = y

def Fits (g : E → D) (old : Manual D) (new : Manual E) :=
  (∀ p x, new.kind p x ↔ old.kind p (g x)) ∧
  (∀ r x y, new.relation r x y ↔ old.relation r (g x) (g y)) ∧
  (∀ x y, new.same x y ↔ old.same (g x) (g y))

def Agrees (g : E → D) (old : Manual D) (new : Manual E) :=
  ∀ (ρ : Assignment E) p, eval new ρ p ↔ eval old (g ∘ ρ) p

theorem shift (g : E → D) (x : E) (ρ : Assignment E) :
    g ∘ bind x ρ = bind (g x) (g ∘ ρ) := by
  funext n
  cases n <;> rfl

theorem transport (g : E → D) (cov : Covers g)
    (old : Manual D) (new : Manual E) (fit : Fits g old new) :
    Agrees g old new := by
  intro ρ p
  induction p generalizing ρ with
  | kind p x => exact fit.1 p (ρ x)
  | relation r x y => exact fit.2.1 r (ρ x) (ρ y)
  | same x y => exact fit.2.2 (ρ x) (ρ y)
  | deny p ih => exact not_congr (ih ρ)
  | both p q ih iq => exact and_congr (ih ρ) (iq ρ)
  | someOne p ih =>
    constructor
    · rintro ⟨x, h⟩
      refine ⟨g x, ?_⟩
      rw [← shift]
      exact (ih _).mp h
    · rintro ⟨x, h⟩
      obtain ⟨y, rfl⟩ := cov x
      rw [← shift] at h
      exact ⟨y, (ih _).mpr h⟩
  | atLeast k p ih =>
    constructor
    · rintro ⟨w, hw, dist⟩
      refine ⟨g ∘ w, ?_, fun i j h => dist i j ((fit.2.2 _ _).mpr h)⟩
      intro i
      change eval old (bind (g (w i)) _) p
      rw [← shift]
      exact (ih _).mp (hw i)
    · rintro ⟨w, hw, dist⟩
      let f := fun i => Classical.choose (cov (w i))
      have eq (i : Fin k) : g (f i) = w i := Classical.choose_spec (cov (w i))
      refine ⟨f, ?_, ?_⟩
      · intro i
        apply (ih _).mpr
        rw [shift, eq]
        exact hw i
      · intro i j h
        have same := (fit.2.2 _ _).mp h
        rw [eq, eq] at same
        exact dist i j same

theorem agreement_iff (g : E → D) (cov : Covers g) (old : Manual D) (new : Manual E) :
    Agrees g old new ↔ Fits g old new := by
  refine ⟨fun h => ?_, transport g cov old new⟩
  exact ⟨fun p x => h (fun _ => x) (.kind p 0),
    fun r x y => h (bind x (fun _ => y)) (.relation r 0 1),
    fun x y => h (bind x (fun _ => y)) (.same 0 1)⟩

def reinterpret (g : E → D) (old : Manual D) (s : E → E → Prop) : Manual E :=
  ⟨fun p x => old.kind p (g x), fun r x y => old.relation r (g x) (g y), s⟩

def Uniform (g : E → D) (s : E → E → Prop) :=
  ∀ old : Manual D, old.same = Eq → Agrees g old (reinterpret g old s)

/-- For a uniform guarantee, arbitrary predicates can single out a missing
    object. A fixed impoverished vocabulary need not do so. -/
theorem uniform_iff (point : E) (g : E → D) (s : E → E → Prop) :
    Uniform g s ↔ Covers g ∧ ∀ x y, s x y ↔ g x = g y := by
  constructor
  · intro h
    let mark (a : D) : Manual D := ⟨fun _ u => u = a, fun _ _ _ => False, Eq⟩
    constructor
    · intro a
      exact (h (mark a) rfl (fun _ => point) (.someOne (.kind 0 0))).mpr ⟨a, rfl⟩
    · intro x y
      exact h (mark (g point)) rfl (bind x (fun _ => y)) (.same 0 1)
  · rintro ⟨cov, compat⟩ old eq
    refine transport g cov old _ ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, ?_⟩
    intro x y
    rw [eq]
    exact compat x y

theorem literal_iff (point : E) (g : E → D) :
    Uniform g Eq ↔ Covers g ∧ Injective g := by
  rw [uniform_iff point g Eq]
  exact and_congr_right (fun _ => ⟨fun h x y => (h x y).mpr,
    fun inj x y => ⟨congrArg g, inj x y⟩⟩)

/-- A fixed decision policy may use the stimulus, the question, and the
    entire pattern of verdicts, including those on more complex questions. -/
theorem responses {S Reply : Type} (g : E → D) (cov : Covers g)
    (old : S → Manual D) (new : S → Manual E)
    (fit : ∀ s, Fits g (old s) (new s)) (ρ : S → Assignment E)
    (respond : S → Formula → (Formula → Prop) → Reply) :
    (fun s q => respond s q (eval (new s) (ρ s))) =
    (fun s q => respond s q (eval (old s) (g ∘ ρ s))) := by
  funext s q
  exact congrArg (respond s q)
    (funext fun p => propext (transport g cov _ _ (fit s) (ρ s) p))

/-- A predicate independently fixed on representatives has an old-language
    extension just in case it cannot distinguish co-representatives. -/
theorem anchor_iff (g : E → D) (fixed : E → Prop) :
    (∃ P : D → Prop, ∀ x, fixed x ↔ P (g x)) ↔
    (∀ x y, g x = g y → (fixed x ↔ fixed y)) := by
  constructor
  · rintro ⟨P, h⟩ x y eq
    rw [h x, h y, eq]
  · intro h
    refine ⟨fun z => ∃ x, g x = z ∧ fixed x, fun x => ⟨fun hx => ⟨x, rfl, hx⟩, ?_⟩⟩
    rintro ⟨y, eq, hy⟩
    exact (h y x eq).mp hy

/-! The forward orientation of a one-to-one proxy. Quantifiers in the
    new manual range over the image, even if the background is larger. -/
def Image (f : D → E) := {y : E // ∃ x, f x = y}

def proxy (f : D → E) (x : D) : Image f := ⟨f x, x, rfl⟩

noncomputable def back (f : D → E) (y : Image f) : D := Classical.choose y.property

theorem proxy_agreement (f : D → E) (inj : Injective f) (m : Manual D) (eq : m.same = Eq)
    (ρ : Assignment D) (p : Formula) :
    eval (reinterpret (back f) m Eq) (proxy f ∘ ρ) p ↔ eval m ρ p := by
  have right (y : Image f) : f (back f y) = y.val := Classical.choose_spec y.property
  have left (x : D) : back f (proxy f x) = x := inj _ _ (right (proxy f x))
  have cov : Covers (back f) := fun x => ⟨_, left x⟩
  have fit : Fits (back f) m (reinterpret (back f) m Eq) := by
    refine ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, ?_⟩
    intro x y
    rw [eq]
    refine ⟨congrArg (back f), fun h => ?_⟩
    exact Subtype.ext ((right x).symm.trans ((congrArg f h).trans (right y)))
  have h := transport _ cov m _ fit (proxy f ∘ ρ) p
  have ass : back f ∘ (proxy f ∘ ρ) = ρ := funext fun i => left (ρ i)
  rwa [ass] at h

theorem shifted_reference :
    Uniform Bool.not Eq ∧ Bool.not true ≠ true := by
  refine ⟨(literal_iff true Bool.not).mpr ⟨?_, ?_⟩, by decide⟩
  · exact fun x => ⟨!x, by cases x <;> rfl⟩
  · intro x y h
    cases x <;> cases y <;> first | rfl | contradiction

/-! A single rabbit and two of its still attached parts. -/
inductive Part where
  | ear
  | tail

def owner (_ : Part) := ()
def belongs (x y : Part) := owner x = owner y

def rabbit : Manual Unit := ⟨fun _ _ => True, fun _ _ _ => False, Eq⟩
def literalParts := reinterpret owner rabbit Eq
def groupedParts := reinterpret owner rabbit belongs

def two : Formula := .atLeast 2 (.kind 0 0)
def question : Formula := .same 0 1
def gestures : Assignment Part := bind .ear (fun _ => .tail)

theorem rabbit_test :
    Agrees owner rabbit groupedParts ∧
    eval rabbit (owner ∘ gestures) question ∧ ¬ eval literalParts gestures question ∧
    ¬ eval rabbit (owner ∘ gestures) two ∧ eval literalParts gestures two ∧
    ¬ eval groupedParts gestures two := by
  have cov : Covers owner := fun _ => ⟨.ear, rfl⟩
  have fit : Fits owner rabbit groupedParts :=
    ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have agree := transport _ cov _ _ fit
  have only : ¬ eval rabbit (owner ∘ gestures) two := by
    rintro ⟨_, _, distinct⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (distinct 0 1 rfl)
  refine ⟨agree, rfl, ?_, only, ?_, fun h => only ((agree gestures two).mp h)⟩
  · exact fun h => Part.noConfusion (show Part.ear = .tail from h)
  · let w : Fin 2 → Part := fun i => if i = 0 then .ear else .tail
    refine ⟨w, fun _ => trivial, ?_⟩
    intro i j h
    change w i = w j at h
    have ident (k : Fin 2) (hn : k ≠ 0) : k = 1 := by omega
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · simp [w, hi, hj] at h
    · simp [w, hi, hj] at h
    · exact (ident i hi).trans (ident j hj).symm

theorem ear_is_an_anchor :
    ¬ ∃ P : Unit → Prop, ∀ x : Part, x = Part.ear ↔ P (owner x) := by
  intro h
  have conflict := ((anchor_iff owner (· = .ear)).mp h .ear .tail rfl).mp rfl
  contradiction

end Reconstruction

end Philosophy.Arguments.Inscrutability
end
