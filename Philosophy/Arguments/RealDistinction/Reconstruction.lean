module

public import Std
import Philosophy.Logic.Paths

/-!
# Descartes — The real distinction of mind and body

Does the possibility of existing apart establish that mind and body are different substances,
or does their difference explain that possibility?
-/

@[expose] public section
namespace Philosophy.Arguments.RealDistinction

namespace Reconstruction

/- A subject is held fixed across possible productions. Attributes may
   vary. An idea may affirm, deny, or leave an attribute open. -/
structure Idea (F : Type) where
  affirms : F → Prop
  denies : F → Prop

structure Creation (W O F : Type) where
  existsAt : W → O → Prop
  has : W → O → F → Prop

variable {W O F : Type}
variable {m : Creation W O F} {x y : O} {f g : F} {d e : Idea F}

def Fits (features : F → Prop) (idea : Idea F) :=
  (∀ h, idea.affirms h → features h) ∧ (∀ h, idea.denies h → ¬ features h)

def Realizes (m : Creation W O F) (x : O) (d : Idea F) :=
  ∃ w, m.existsAt w x ∧ Fits (m.has w x) d

def Productive (m : Creation W O F) (clear : O → Idea F → Prop) :=
  ∀ x d, clear x d → Realizes m x d

def Essential (m : Creation W O F) (x : O) (f : F) :=
  ∀ w, m.existsAt w x → m.has w x f

def Without (m : Creation W O F) (x y : O) :=
  ∃ w, m.existsAt w x ∧ ¬ m.existsAt w y

def Separable (m : Creation W O F) (x y : O) :=
  Without m x y ∧ Without m y x

theorem apart_implies_distinct (h : Without m x y) : x ≠ y := by
  obtain ⟨_, here, absent⟩ := h
  exact fun eq => absent (eq ▸ here)

/-- One genuine exclusion suffices for nonidentity. The converse
    description and any claim about isolating a substance are unused. -/
theorem excludes_identity (h : Realizes m x d) (denial : d.denies g)
    (essence : Essential m y g) : x ≠ y := by
  obtain ⟨w, hx, fit⟩ := h
  intro eq
  subst y
  exact fit.2 g denial (essence w hx)

/- A separate analysis of divine power. A directed edge names a
   requirement on coexistence among created things, excluding the creator.
   Closure and the permission to retain closed sets are independent claims. -/

def Closed (need : O → O → Prop) (s : O → Prop) :=
  ∀ a b, s a → need a b → s b

def Respects (m : Creation W O F) (need : O → O → Prop) :=
  ∀ w, Closed need (m.existsAt w)

def CanRetain (m : Creation W O F) (need : O → O → Prop) :=
  ∀ w (s : O → Prop), Closed need s →
    ∃ u, ∀ a, m.existsAt u a ↔ m.existsAt w a ∧ s a

inductive Reaches (need : O → O → Prop) (a : O) : O → Prop where
  | self : Reaches need a a
  | step {b c : O} : Reaches need a b → need b c → Reaches need a c

def Substance (need : O → O → Prop) (a : O) := ∀ b, need a b → b = a

variable {need : O → O → Prop}

theorem closed_path {s : O → Prop} (hs : Closed need s) (hx : s x)
    (h : Reaches need x y) : s y :=
  Logic.Paths.forward (p := s) ((Logic.Paths.directed Reaches.rec).mp h)
    (fun a b edge ha => hs a b ha edge) hx

theorem meets_no_other (independent : Substance need x) (p : Reaches need x y) :
    y = x :=
  closed_path (s := fun b => b = x) (fun _ _ eq edge => independent _ (eq ▸ edge)) rfl p

theorem without_iff (required : Respects m need) (power : CanRetain m need)
    (actual : ∃ w, m.existsAt w x) :
    Without m x y ↔ ¬ Reaches need x y := by
  constructor
  · rintro ⟨w, here, no⟩ path
    exact no (closed_path (required w) here path)
  · intro no
    obtain ⟨w, h⟩ := actual
    have closed : Closed need (Reaches need x) :=
      fun _ _ path edge => .step path edge
    obtain ⟨u, restrict⟩ := power w _ closed
    exact ⟨u, (restrict x).mpr ⟨h, .self⟩, fun e => no ((restrict y).mp e).2⟩

/-- For independent substances, the modal and numerical tests agree.
    Possibility of the subjects follows from production of their ideas. -/
theorem distinction_iff (required : Respects m need) (power : CanRetain m need)
    (subX : Substance need x) (subY : Substance need y)
    (hx : ∃ w, m.existsAt w x) (hy : ∃ w, m.existsAt w y) :
    Separable m x y ↔ x ≠ y := by
  refine ⟨fun h => apart_implies_distinct h.1, fun ne => ?_⟩
  exact ⟨(without_iff required power hx).mpr (fun p => ne (meets_no_other subX p).symm),
    (without_iff required power hy).mpr (fun p => ne (meets_no_other subY p))⟩

/-- Descartes' two ideas presented in parallel. Either exclusion route
    suffices. Both clear ideas here secure producibility in both directions. -/
def Opposed (d e : Idea F) (f g : F) :=
  d.affirms f ∧ d.denies g ∧ e.affirms g ∧ e.denies f

theorem real_distinction {clear : O → Idea F → Prop}
    (productive : Productive m clear) (mind : clear x d) (body : clear y e)
    (content : Opposed d e f g)
    (essences : Essential m x f ∨ Essential m y g)
    (subX : Substance need x) (subY : Substance need y)
    (required : Respects m need) (power : CanRetain m need) :
    x ≠ y ∧ Separable m x y := by
  have hx := productive x d mind
  have hy := productive y e body
  have distinct : x ≠ y := by
    rcases essences with left | right
    · exact Ne.symm (excludes_identity hy content.2.2.2 left)
    · exact excludes_identity hx content.2.1 right
  obtain ⟨w, a, _⟩ := hx
  obtain ⟨u, b, _⟩ := hy
  exact ⟨distinct, (distinction_iff required power subX subY ⟨w, a⟩ ⟨u, b⟩).mpr distinct⟩

/- Models admitting all closed populations, with fixed attributes. -/

def plans (rel : O → O → Prop) (attributes : O → F → Prop) :
    Creation {s : O → Prop // Closed rel s} O F :=
  ⟨fun w => w.val, fun _ => attributes⟩

theorem plan_rules (rel : O → O → Prop) (attributes : O → F → Prop) :
    Respects (plans rel attributes) rel ∧ CanRetain (plans rel attributes) rel := by
  refine ⟨fun w => w.property, ?_⟩
  intro w s h
  have intersection : Closed rel (fun a => w.val a ∧ s a) :=
    fun a b ha edge => ⟨w.property a b ha.1 edge, h a b ha.2 edge⟩
  exact ⟨⟨_, intersection⟩, fun _ => Iff.rfl⟩

def allPresent (rel : O → O → Prop) : {s : O → Prop // Closed rel s} :=
  ⟨fun _ => True, fun _ _ _ _ => True.intro⟩

inductive Created where | mind | body
inductive Attribute where | thought | extension
open Created Attribute

def nativeFeature : Created → Attribute
  | mind => thought
  | body => extension

def profile (a : Created) : Idea Attribute :=
  ⟨fun f => nativeFeature a = f, fun f => nativeFeature a ≠ f⟩

def clearProfile (a : Created) (d : Idea Attribute) := d = profile a

def two (rel : Created → Created → Prop) :=
  plans rel (fun a f => nativeFeature a = f)

theorem compatible (rel : Created → Created → Prop) :
    Productive (two rel) clearProfile ∧
    Essential (two rel) mind thought ∧ Essential (two rel) body extension ∧
    (∃ w, (two rel).existsAt w mind ∧ (two rel).existsAt w body) := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, allPresent rel, True.intro, True.intro⟩
  rintro a _ rfl
  exact ⟨allPresent rel, True.intro, fun _ h => h, fun _ h => h⟩

theorem opposite_content : Opposed (profile mind) (profile body) thought extension :=
  ⟨rfl, fun h => Attribute.noConfusion h, rfl, fun h => Attribute.noConfusion h⟩

theorem independent_model :
    Separable (two Eq) mind body ∧
    (∃ w, (two Eq).existsAt w mind ∧ (two Eq).existsAt w body) := by
  have prod := compatible Eq
  have rules := plan_rules Eq (fun a f => nativeFeature a = f)
  exact ⟨(real_distinction prod.1 (x := mind) (y := body) rfl rfl opposite_content
    (Or.inl prod.2.1) (fun _ h => h.symm) (fun _ h => h.symm)
    rules.1 rules.2).2, prod.2.2.2⟩

def bothRequired (_ _ : Created) := True

theorem inseparable_model :
    Productive (two bothRequired) clearProfile ∧
    Essential (two bothRequired) mind thought ∧ Essential (two bothRequired) body extension ∧
    Respects (two bothRequired) bothRequired ∧ CanRetain (two bothRequired) bothRequired ∧
    mind ≠ body ∧ ¬ Without (two bothRequired) mind body ∧
      ¬ Without (two bothRequired) body mind := by
  have prod := compatible bothRequired
  have rules := plan_rules bothRequired (fun a f => nativeFeature a = f)
  refine ⟨prod.1, prod.2.1, prod.2.2.1, rules.1, rules.2,
    excludes_identity (prod.1 mind _ rfl) opposite_content.2.1 prod.2.2.1, ?_, ?_⟩
  · rintro ⟨w, hm, hb⟩
    exact hb (w.property _ _ hm True.intro)
  · rintro ⟨w, hb, hm⟩
    exact hm (w.property _ _ hb True.intro)

/- Both descriptions may pick out the same subject. Test omission and
   positive exclusion separately, with and without essential properties. -/

def partialView (f : Attribute) : Idea Attribute := ⟨fun g => g = f, fun _ => False⟩
def combined : Creation Unit Unit Attribute := ⟨fun _ _ => True, fun _ _ _ => True⟩

theorem mere_omission :
    Realizes combined () (partialView thought) ∧ Realizes combined () (partialView extension) ∧
    ¬ (partialView thought).affirms extension ∧ ¬ (partialView extension).affirms thought ∧
    Essential combined () thought ∧ Essential combined () extension ∧
    ¬ Realizes combined () (profile mind) ∧ ¬ Without combined () () := by
  have h (f) : Realizes combined () (partialView f) :=
    ⟨(), True.intro, fun _ _ => True.intro, fun _ h => False.elim h⟩
  exact ⟨h _, h _, fun h => Attribute.noConfusion h, fun h => Attribute.noConfusion h,
    fun _ _ => True.intro, fun _ _ => True.intro,
    fun r => excludes_identity r opposite_content.2.1 (fun _ _ => True.intro) rfl,
    fun w => apart_implies_distinct w rfl⟩

def alternating : Creation Created Unit Attribute :=
  ⟨fun _ _ => True, fun w _ f => nativeFeature w = f⟩

theorem variable_traits :
    Realizes alternating () (profile mind) ∧ Realizes alternating () (profile body) ∧
    ¬ Essential alternating () thought ∧ ¬ Essential alternating () extension ∧
    ¬ Separable alternating () () := by
  have h (k) : Realizes alternating () (profile k) :=
    ⟨k, True.intro, fun _ h => h, fun _ h => h⟩
  exact ⟨h _, h _, fun e => Attribute.noConfusion (e body True.intro),
    fun e => Attribute.noConfusion (e mind True.intro), fun h => apart_implies_distinct h.1 rfl⟩

/- Arnauld's challenge in rational Cartesian coordinates. The common
   vertex is the origin. Orthogonality forces the squared-length identity. -/
structure Legs where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def perpendicular (t : Legs) := t.a * t.c + t.b * t.d = 0
def squares (t : Legs) :=
  (t.a - t.c)*(t.a - t.c) + (t.b - t.d)*(t.b - t.d) =
    t.a*t.a + t.b*t.b + (t.c*t.c + t.d*t.d)

theorem pythagoras (t : Legs) (right : perpendicular t) : squares t := by
  unfold perpendicular at right
  unfold squares
  grind

inductive Geometry where | rightAngle | lengthLaw
open Geometry

def geometry : Creation Legs Unit Geometry :=
  ⟨fun _ _ => True, fun t _ g => match g with
    | rightAngle => perpendicular t
    | lengthLaw => squares t⟩

def rightOnly : Idea Geometry := ⟨fun g => g = rightAngle, fun _ => False⟩
def rightDenying : Idea Geometry := ⟨fun g => g = rightAngle, fun g => g = lengthLaw⟩

theorem arnauld :
    Realizes geometry () rightOnly ∧ ¬ rightOnly.affirms lengthLaw ∧
    ¬ Realizes geometry () rightDenying := by
  refine ⟨?_, fun h => Geometry.noConfusion h, ?_⟩
  · refine ⟨⟨3,0,0,4⟩, True.intro, ?_, fun _ h => False.elim h⟩
    rintro _ rfl
    change (3 : Rat)*0 + 0*4 = 0
    grind
  · rintro ⟨t, _, h⟩
    exact h.2 lengthLaw rfl (pythagoras t (h.1 rightAngle rfl))

end Reconstruction

end Philosophy.Arguments.RealDistinction
end
