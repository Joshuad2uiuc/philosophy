module

public import Philosophy.Logic.Studies.Relevance

/-!
# Relevant logic B with Routley star

Use the simplified semantics discussed by Priest, Tanaka and Weber in
“Paraconsistent Logic” §3.7 and by Priest in *An Introduction to
Non-Classical Logic* §§10.2.4–10.2.8. A normal point sees exactly the
diagonal pairs. Its star need not be normal. No extra ternary constraints
are imposed outside the normal points.

Propositions are arbitrary predicates on points. A schema is tested on all
such predicates, so atoms can name any of them. Consequence preserves truth
at normal points. Turning a rule into an implication can bring non-normal
points into play. The final examples vary just the ternary relation.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Star

open Philosophy.Logic.Studies.Relevance

structure Frame (W : Type) where
  normal : W → Prop
  inhabited : ∃ w, normal w
  link : W → W → W → Prop
  diagonal : ∀ w, normal w → ∀ x y, link w x y ↔ x = y
  star : W → W
  involutive : ∀ w, star (star w) = w

variable {W : Type} (F : Frame W) (A B : W → Prop)

def conj (w : W) := A w ∧ B w
def disj (w : W) := A w ∨ B w
def neg (w : W) := ¬A (F.star w)
def arrow (w : W) := ∀ x y, F.link w x y → A x → B y

def Valid := ∀ w, F.normal w → A w
def Entails := ∀ w, F.normal w → A w → B w

/-- The underlying evaluation is two-valued at each point. This step uses
classical double-negation elimination for arbitrary predicates. -/
theorem double_negation (w : W) : neg F (neg F A) w ↔ A w := by
  unfold neg
  rw [F.involutive]
  exact Classical.not_not

theorem normal_arrow {w : W} (n : F.normal w) :
    arrow F A B w ↔ ∀ x, A x → B x := by
  constructor
  · exact fun h x => h x x ((F.diagonal w n x x).mpr rfl)
  · intro h x y r
    obtain rfl := (F.diagonal w n x y).mp r
    exact h x

theorem valid_arrow : Valid F (arrow F A B) ↔ ∀ x, A x → B x := by
  obtain ⟨w, hw⟩ := F.inhabited
  exact ⟨fun h => (normal_arrow F A B hw).mp (h w hw),
    fun h _ n => (normal_arrow F A B n).mpr h⟩

theorem modus_ponens : Entails F (conj (arrow F A B) A) B :=
  fun w n h => (normal_arrow F A B n).mp h.1 w h.2

theorem contraposition : Entails F (arrow F A B) (arrow F (neg F B) (neg F A)) := by
  intro w n h
  rw [normal_arrow F _ _ n]
  exact fun x noB yesA => noB ((normal_arrow F _ _ n).mp h (F.star x) yesA)

/-- This is the *formula* corresponding to detachment. Necessity uses
a singleton antecedent and the set of its outputs as the consequent. -/
theorem detachment_iff :
    (∀ P Q, Valid F (arrow F (conj (arrow F P Q) P) Q)) ↔
      ∀ w, F.link w w w := by
  constructor
  · intro law w
    let P := fun x => x = w
    let Q := F.link w w
    apply (valid_arrow F _ _).mp (law P Q) w
    refine ⟨?_, rfl⟩
    rintro x y r (e : x = w)
    rw [e] at r
    exact r
  · intro diag P Q
    exact (valid_arrow F _ _).mpr (fun w h => h.1 w w (diag w) h.2)

/-- Priest’s C8 requires this reversal even at non-normal points. -/
def Reversal : Prop :=
  ∀ a b c, F.link a b c → F.link a (F.star c) (F.star b)

theorem contraposition_of_reversal (flip : Reversal F) (P Q : W → Prop) :
    Valid F (arrow F (arrow F P Q) (arrow F (neg F Q) (neg F P))) := by
  rw [valid_arrow]
  intro a pq b c r nq p
  exact nq (pq _ _ (flip a b c r) p)

/-- Recovering a particular link from the schema uses classical reasoning. -/
theorem contraposition_iff :
    (∀ P Q, Valid F (arrow F (arrow F P Q) (arrow F (neg F Q) (neg F P)))) ↔
      Reversal F := by
  constructor
  · intro law a b c h
    let P := fun x => x = F.star c
    let Q := F.link a (F.star c)
    have input : arrow F P Q a := by
      rintro x y r (e : x = F.star c)
      rw [e] at r
      exact r
    have rev := (valid_arrow F _ _).mp (law P Q) a input
    exact Classical.byContradiction (fun missing => rev b c h missing rfl)
  · exact contraposition_of_reversal F

/-- Recover the functional models of the implication study by designating
the unit and choosing any involution for negation. -/
def functional (G : Relevant.Frame W) (s : W → W) (h : ∀ x, s (s x) = x) : Frame W where
  normal := fun x => x = G.zero
  inhabited := ⟨G.zero, rfl⟩
  link a b c := G.join a b = c
  diagonal := by
    rintro _ rfl x y
    rw [G.unitL]
  star := s
  involutive := h

theorem functional_arrow (G : Relevant.Frame W) (s : W → W) (h : ∀ x, s (s x) = x)
    (w : W) : arrow (functional G s h) A B w ↔ Relevant.arrow G A B w := by
  constructor
  · exact fun k x => k x _ rfl
  · intro k x y e
    change G.join w x = y at e
    rw [← e]
    exact k x

/- The two points are named false and true. These names are addresses.
In each frame false is the sole normal point and star swaps the two.
The two link tables differ only at the input pair (true, true). -/
def joined : Frame Bool := functional Relevant.bits Bool.not (by decide)

def parity : Frame Bool :=
  functional ⟨false, Bool.xor, by decide, by decide⟩ Bool.not (by decide)

def p (w : Bool) := w = false
def q (w : Bool) := w = true

/-- A report and its negation hold together at the normal point. There
is a gap for the same report at its star. Replacing the conditional by
the disjunction would permit a failed application of modus ponens. -/
theorem conflicting_reports :
    joined.normal false ∧ conj p (neg joined p) false ∧
    ¬q false ∧ ¬arrow joined p q false ∧ disj (neg joined p) q false ∧
    ¬p true ∧ ¬neg joined p true := by
  have noQ : ¬q false := Bool.false_ne_true
  have noP : ¬p true := (Ne.symm Bool.false_ne_true)
  exact ⟨rfl, ⟨rfl, noP⟩, noQ, fun pq => noQ (pq false false rfl rfl),
    Or.inl noP, noP, fun np => np rfl⟩

/-- Detachment works at every normal point. For the corresponding formula
the parity model also tests the other point, where q and q → p hold
together without p. Joining a bit with itself instead preserves the bit. -/
theorem detachment_boundary :
    (∀ P Q, Entails parity (conj (arrow parity P Q) P) Q) ∧
    ¬Valid parity (arrow parity (conj (arrow parity q p) q) p) ∧
    (∀ P Q, Valid joined (arrow joined (conj (arrow joined P Q) P) Q)) := by
  refine ⟨modus_ponens parity, ?_, (detachment_iff joined).mpr ?_⟩
  · intro law
    have qp : arrow parity q p true := by
      intro x y r e
      change Bool.xor true x = y at r
      change x = true at e
      rw [e] at r
      exact r.symm
    exact (Ne.symm Bool.false_ne_true) ((valid_arrow parity _ _).mp law true ⟨qp, rfl⟩)
  · change ∀ w : Bool, (w || w) = w
    decide

/-- The comparison reverses for the contraposition formula. In joined,
a conditional at true always sends its inputs to true. This works for
p → q and fails for ¬q → ¬p. The parity table satisfies C8. -/
theorem contraposition_boundary :
    (∀ P Q, Entails joined (arrow joined P Q) (arrow joined (neg joined Q) (neg joined P))) ∧
    ¬Valid joined (arrow joined (arrow joined p q) (arrow joined (neg joined q) (neg joined p))) ∧
    (∀ P Q, Valid parity (arrow parity (arrow parity P Q)
      (arrow parity (neg parity Q) (neg parity P)))) := by
  refine ⟨contraposition joined, ?_, contraposition_of_reversal parity ?_⟩
  · intro law
    have pq : arrow joined p q true := by
      intro x y r _
      change (true || x) = y at r
      exact r.symm
    have rev := (valid_arrow joined _ _).mp law true pq
    exact rev true true rfl Bool.false_ne_true rfl
  · change ∀ a b c : Bool, Bool.xor a b = c → Bool.xor a (!c) = (!b)
    decide

end Philosophy.Logic.Studies.Star
