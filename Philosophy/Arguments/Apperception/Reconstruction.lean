module

public import Std
import Philosophy.Logic.Paths

/-!
# Kant — Unity of apperception

If each pair of representations can be thought together, must one subject be able to combine
them all?
-/

@[expose] public section
namespace Philosophy.Arguments.Apperception

namespace Reconstruction

/-- m s e x says that representation x can enter a self-conscious synthesis
    e from perspective s. Episodes are possible acts, not actual performances. -/
abbrev Access (S E X : Type) := S → E → X → Prop

variable {S E X : Type} (m : Access S E X)

def Can (s : S) (x : X) : Prop := ∃ e, m s e x

def SameSubject (s : S) : Prop := ∀ x, Can m s x

def Joint (s : S) : Prop := ∃ e, ∀ x, m s e x

def Exclusive : Prop := ∀ x s t, Can m s x → Can m t x → s = t

def Linked (x y : X) : Prop := ∃ s e, m s e x ∧ m s e y

def Fuse : Prop :=
  ∀ s e f, ∃ g, ∀ x, m s e x ∨ m s f x → m s g x

inductive Path (edge : X → X → Prop) : X → X → Prop where
  | stay (x : X) : Path edge x x
  | link {x y} : edge x y → Path edge x y
  | reverse {x y} : Path edge x y → Path edge y x
  | chain {x y z} : Path edge x y → Path edge y z → Path edge x z

def Connected (edge : X → X → Prop) : Prop := ∃ a, ∀ x, Path edge a x

theorem carry (own : Exclusive m) {x y : X} (p : Path (Linked m) x y)
    (s : S) : Can m s x ↔ Can m s y := by
  have same : Equivalence (fun a b => Can m s a ↔ Can m s b) :=
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
  refine Logic.Paths.respects (s := fun a b => Can m s a ↔ Can m s b) same ?_
    ((Logic.Paths.reversible Path.rec).mp p)
  rintro a b ⟨t, e, u, v⟩
  constructor
  · intro ha
    have st := own a s t ha ⟨e,u⟩
    exact ⟨e, st.symm ▸ v⟩
  · intro hb
    have st := own b s t hb ⟨e,v⟩
    exact ⟨e, st.symm ▸ u⟩

theorem common_perspective (own : Exclusive m) (access : ∀ x, ∃ s, Can m s x)
    (net : Connected (Linked m)) :
    ∃ s, SameSubject m s ∧ ∀ t, SameSubject m t → t = s := by
  obtain ⟨a, p⟩ := net
  obtain ⟨s, start⟩ := access a
  exact ⟨s, fun x => (carry m own (p x) s).mp start, fun t h => own a t s (h a) start⟩

theorem combine_list (fuse : Fuse m) (s : S) (seed : E)
    (xs : List X) : ∃ e, ∀ x ∈ xs, Can m s x → m s e x := by
  induction xs with
  | nil => exact ⟨seed, by simp⟩
  | cons a xs ih =>
    obtain ⟨e, he⟩ := ih
    by_cases h : Can m s a
    · obtain ⟨f, hf⟩ := h
      obtain ⟨g, hg⟩ := fuse s e f
      refine ⟨g, ?_⟩
      intro x mem c
      rcases List.mem_cons.mp mem with eq | rest
      · subst x
        exact hg a (Or.inr hf)
      · exact hg x (Or.inl (he x rest c))
    · refine ⟨e, ?_⟩
      intro x mem c
      rcases List.mem_cons.mp mem with eq | rest
      · subst x
        exact False.elim (h c)
      · exact he x rest c

/-- On a finite manifold, closure under binary synthesis is equivalent to
    a possible act covering everything each perspective can take up separately. -/
theorem fusion_iff (finite : ∃ xs : List X, ∀ x, x ∈ xs) (seed : E) :
    Fuse m ↔ ∀ s, ∃ e, ∀ x, Can m s x → m s e x := by
  constructor
  · intro f s
    obtain ⟨xs, all⟩ := finite
    obtain ⟨e, h⟩ := combine_list m f s seed xs
    exact ⟨e, fun x => h x (all x)⟩
  · intro h s e f
    obtain ⟨g, hg⟩ := h s
    exact ⟨g, fun x hx => hg x (hx.elim (fun a => ⟨e,a⟩) (fun a => ⟨f,a⟩))⟩

theorem finite_unity (finite : ∃ xs : List X, ∀ x, x ∈ xs) (own : Exclusive m)
    (access : ∀ x, ∃ s, Can m s x) (net : Connected (Linked m)) (fuse : Fuse m) :
    ∃ s, Joint m s ∧ ∀ t, SameSubject m t → t = s := by
  obtain ⟨s, same, unique⟩ := common_perspective m own access net
  obtain ⟨x, _⟩ := net
  obtain ⟨seed, _⟩ := same x
  obtain ⟨e, h⟩ := (fusion_iff m finite seed).mp fuse s
  exact ⟨s, ⟨e, fun y => h y (same y)⟩, unique⟩

/-- A relational alternative. Each perspective is itself a collection of
    representations. The generating links can be associations. -/
def bundle (r : X → X → Prop) : Access (X → Prop) Unit X :=
  fun s _ x => s = Path r x

theorem bundle_path (r : X → X → Prop) (x y : X) :
    Linked (bundle r) x y ↔ Path r x y := by
  constructor
  · rintro ⟨s, _, a, b⟩
    change s = Path r x at a
    change s = Path r y at b
    have eq : Path r x = Path r y := a.symm.trans b
    exact (congrFun eq y).symm ▸ Path.stay y
  · intro p
    refine ⟨Path r x, (), rfl, ?_⟩
    change Path r x = Path r y
    funext z
    exact propext ⟨Path.chain (Path.reverse p), Path.chain p⟩

theorem bundle_unity (r : X → X → Prop) (net : Connected r) :
    Exclusive (bundle r) ∧ Fuse (bundle r) ∧ ∃ s, Joint (bundle r) s := by
  obtain ⟨a, h⟩ := net
  refine ⟨?_, ?_, Path r a, (), ?_⟩
  · rintro x s t ⟨_, hs⟩ ⟨_, ht⟩
    exact Eq.trans hs (Eq.symm ht)
  · intro s _ _
    exact ⟨(), fun _ hx => hx.elim id id⟩
  · intro x
    obtain ⟨s, _, sa, sx⟩ := (bundle_path r a x).mpr (h x)
    exact Eq.trans (Eq.symm sa) sx

/-- Three representations: a colour, a shape and a position. -/
inductive Item where
  | colour | shape | position
  deriving DecidableEq
open Item

theorem third (x y : Item) : ∃ z : Item, x ≠ z ∧ y ≠ z := by
  cases x <;> cases y <;>
    first | exact ⟨colour, by decide⟩ | exact ⟨shape, by decide⟩ | exact ⟨position, by decide⟩

def overlap : Access Item Unit Item := fun s _ x => x ≠ s
def limited : Access Unit Item Item := fun _ e x => x ≠ e

def assoc (x y : Item) : Prop :=
  (x = colour ∧ y = shape) ∨ (x = shape ∧ y = position)

theorem connected_bundle :
    ¬ assoc colour position ∧ Linked (bundle assoc) colour position ∧
    Exclusive (bundle assoc) ∧ Fuse (bundle assoc) ∧ ∃ s, Joint (bundle assoc) s := by
  have left : Path assoc colour shape := .link (Or.inl ⟨rfl, rfl⟩)
  have right : Path assoc shape position := .link (Or.inr ⟨rfl, rfl⟩)
  refine ⟨by simp [assoc], (bundle_path assoc _ _).mpr (.chain left right), bundle_unity _ ?_⟩
  refine ⟨shape, ?_⟩
  intro x
  cases x with
  | colour => exact .reverse left
  | shape => exact .stay _
  | position => exact right

def separate : Access Bool Unit Bool := fun s _ x => s = x

theorem isolated :
    Exclusive separate ∧ Fuse separate ∧ (∀ x, ∃ s, Can separate s x) ∧
    ¬ ∃ s, SameSubject separate s := by
  refine ⟨?_, fun _ _ _ => ⟨(), fun _ h => h.elim id id⟩,
    fun x => ⟨x, (), rfl⟩, ?_⟩
  · rintro x s t ⟨_, sx⟩ ⟨_, tx⟩
    exact Eq.trans sx (Eq.symm tx)
  · rintro ⟨s, h⟩
    obtain ⟨_, sf⟩ := h false
    obtain ⟨_, st⟩ := h true
    exact Bool.false_ne_true (Eq.trans (Eq.symm sf) st)

theorem no_common_subject :
    (∀ x y, Linked overlap x y) ∧ Fuse overlap ∧ ¬ Exclusive overlap ∧
    ¬ ∃ s, SameSubject overlap s := by
  refine ⟨?_, fun _ _ _ => ⟨(), fun _ h => h.elim id id⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨z, h⟩ := third x y
    exact ⟨z, (), h⟩
  · intro own
    have eq := own colour shape position ⟨(), by intro h; cases h⟩ ⟨(), by intro h; cases h⟩
    cases eq
  · rintro ⟨s, h⟩
    obtain ⟨_, no⟩ := h s
    exact no rfl

theorem no_joint_act :
    Exclusive limited ∧ SameSubject limited () ∧ (∀ x y, Linked limited x y) ∧
    ¬ Joint limited () ∧ ¬ Fuse limited := by
  have pair : ∀ x y, Linked limited x y := by
    intro x y
    obtain ⟨z, h⟩ := third x y
    exact ⟨(), z, h⟩
  have access : SameSubject limited () := by
    intro x
    obtain ⟨e, hx, _⟩ := third x x
    exact ⟨e, hx⟩
  have fail : ¬ Joint limited () := by
    rintro ⟨e, h⟩
    exact h e rfl
  refine ⟨fun _ _ _ _ _ => rfl, access, pair, fail, ?_⟩
  intro fuse
  obtain ⟨g, h⟩ := fuse () colour shape
  apply h g _ rfl
  cases g <;> simp [limited]

def growing : Access Unit Nat Nat := fun _ e x => x ≤ e

theorem finite_limit :
    Fuse growing ∧ SameSubject growing () ∧ ¬ Joint growing () := by
  refine ⟨?_, fun x => ⟨x, Nat.le_refl _⟩, ?_⟩
  · intro s e f
    exact ⟨e + f, fun x h => h.elim
      (fun a => Nat.le_trans a (Nat.le_add_right _ _))
      (fun a => Nat.le_trans a (Nat.le_add_left _ _))⟩
  · rintro ⟨e, h⟩
    exact Nat.not_succ_le_self _ (h (e+1))

end Reconstruction

end Philosophy.Arguments.Apperception
end
