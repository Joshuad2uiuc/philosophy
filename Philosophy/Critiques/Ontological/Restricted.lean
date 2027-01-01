module

public import Philosophy.Arguments.Ontological.Distinguishability
public import Philosophy.Critiques.Ontological.Gaunilo
public import Philosophy.Critiques.Ontological.Kant
public import Philosophy.Critiques.Ontological.Hume

/-!
# Six objections with a restricted property quantifier

Robert C. Koons, [Sobel on Gödel’s Ontological Proof](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=9),
§3, pp. 9–11, IN1–IN3, discusses complements, intersections and why a
property identifying an individual might be excluded. We test semantic
ranges in the library's Scott reconstruction. These examples give neither
a criterion of intrinsicness nor a semantics for unrestricted abstraction.

Everywhere below individuals form a fixed population. Property quantifiers
in Godlikeness, essence, necessary existence and the postulates range over
the same admitted properties. We vary the range explicitly. In particular
the existence of a Lean predicate does not by itself give admission.
The readings of the objections are those of the three imported critiques.
-/

@[expose] public section
namespace Philosophy.Critiques.Ontological.Restricted

open Philosophy.Arguments.Ontological
open ScottKB ScottKB.Admissible ScottKB.Varying PropertyRanges Anonymity
open ScottKB.Tests (Three allR)

variable {W I : Type} {r : Access W} {d : Domain W I} {p : Positive W I}

/-- Keep closure, admission of the two defined properties and Scott's
first, second and fourth axioms. Neither A3 nor A5 is included. -/
structure Background (h : Domain W I) (s : Access W) (pos : Positive W I) : Prop where
  complements : ∀ q, h q → h (neg q)
  intersections : meets h
  godAllowed : h (god h pos)
  necAllowed : h (nec h everywhere s)
  a1a : ∀ q, h q → ∀ w, pos (neg q) w → ¬ pos q w
  a1b : ∀ q, h q → ∀ w, ¬ pos q w → pos (neg q) w
  a2 : ∀ q f, h q → h f → ∀ w, pos q w → entailsAt everywhere s q f w → pos f w
  a4 : ∀ q, h q → ∀ w, pos q w → box s (pos q) w

/-- Extend the three-person majority test to two connected worlds.
Admitted properties are constant across worlds for each individual. -/
abbrev fixed : Domain Bool Three := EdgeRigid allR
def tally : Positive Bool Three :=
  fun q _ => ScottKB.Tests.majority (fun x _ => q x true) ()

theorem tally_empty (x : Three) (w : Bool) : ¬ god fixed tally x w := by
  intro g
  apply ScottKB.Tests.majority_no_g x
  intro q h
  exact g (fun y _ => q y ()) (fun _ _ _ _ => Iff.rfl) h

theorem tally_ne (x : Three) (w : Bool) : nec fixed everywhere allR x w :=
  fun _ h ess v e => ⟨x, trivial, (h x w v e).mp ess.1⟩

theorem tally_rules :
    Background fixed allR tally ∧ valid (tally (nec fixed everywhere allR)) ∧
    ¬ (∀ q, fixed q) := by
  obtain ⟨a, b, c, _⟩ := ScottKB.Tests.omit_a3
  refine ⟨⟨fun _ h x w v e => not_congr (h x w v e), ?_,
    fun x w v _ => iff_of_false (tally_empty x w) (tally_empty x v),
    fun x w v _ => iff_of_true (tally_ne x w) (tally_ne x v),
    fun q _ _ => a (fun x _ => q x true) (),
    fun q _ _ => b (fun x _ => q x true) (), ?_, fun _ _ _ h _ _ => h⟩,
    fun _ => .inl ⟨tally_ne .a true, tally_ne .b true⟩, ?_⟩
  · intro f ok x w v e
    exact ⟨fun t q member => (ok q member x w v e).mp (t q member),
      fun t q member => (ok q member x w v e).mpr (t q member)⟩
  · intro q f _ _ _ pos entail
    exact c (fun x _ => q x true) (fun x _ => f x true) () pos
      (fun _ _ x => entail true trivial x trivial)
  · intro all
    exact Bool.noConfusion ((all (fun _ w => w = true) .a true false trivial).mp rfl)

/-! ## Gaunilo -/

/-- Joint possibility is exactly the disputed global A3 under this
background. Symmetry transports the positivity of G back from its witness. -/
theorem possible_iff (s : Background d r p) (sym : B r) :
    valid (p (god d p)) ↔ valid (dia r (ex (god d p))) := by
  constructor
  · intro a3 w
    apply Classical.byContradiction
    intro none
    have ok := s.godAllowed
    exact s.a1a _ ok w (s.a2 _ _ ok (s.complements _ ok) w (a3 w)
      (fun v e x _ gx _ => none ⟨v, e, x, gx⟩)) (a3 w)
  · intro live w
    obtain ⟨v, edge, x, gx⟩ := live w
    have pos : p (god d p) v := Classical.byContradiction fun h =>
      gx _ (s.complements _ s.godAllowed) (s.a1b _ s.godAllowed v h) gx
    exact s.a4 _ s.godAllowed v pos w (sym w v edge)

/-- Each pair works at each world. Even closing the property range
under arbitrary fixed intersections leaves the joint description empty. -/
theorem hearing :
    Background fixed allR tally ∧ valid (tally (nec fixed everywhere allR)) ∧
    (∀ q f, fixed q → fixed f → ∀ w, tally q w → tally f w → ∃ x, q x w ∧ f x w) ∧
    ¬ valid (tally (god fixed tally)) ∧ (∀ w, ¬ dia allR (ex (god fixed tally)) w) := by
  obtain ⟨s, five, _⟩ := tally_rules
  have empty : ∀ w, ¬ dia allR (ex (god fixed tally)) w :=
    fun _ ⟨v, _, x, g⟩ => tally_empty x v g
  refine ⟨s, five, ?_, fun h => empty true ((possible_iff s sym_all).mp h true), empty⟩
  intro q f hq hf w y z
  obtain ⟨sc, sym⟩ := singleton_model
  have pairs := (Gaunilo.hearing_scott sc sym).2.1
  obtain ⟨x, a, b⟩ := pairs (fun i _ => q i true) (fun i _ => f i true) y z
  exact ⟨x, (hq x true w trivial).mp a, (hf x true w trivial).mp b⟩

def qualified (h : Domain W I) (pos : Positive W I) (kind : Property W I) :
    Property W I := fun x w => god h pos x w ∧ kind x w

theorem qualifies (closed : meets d) (sc : Postulates d everywhere r p)
    {kind : Property W I} (ok : d kind) : d (qualified d p kind) := by
  let f := fun q => q = god d p ∨ q = kind
  have h := closed f (by rintro _ (rfl | rfl); exact sc.godAllowed; exact ok)
  have eq : qualified d p kind = (fun x w => ∀ q, f q → q x w) := by
    funext x w
    apply propext
    constructor
    · rintro ⟨g, k⟩ _ (rfl | rfl)
      · exact g
      · exact k
    · exact fun t => ⟨t _ (.inl rfl), t _ (.inr rfl)⟩
  exact eq.symm ▸ h

/-- The island test transfers to admitted kinds. Necessary qualification
requires some suitable bearer at each successor, with no identity condition. -/
theorem island (sc : Postulates d everywhere r p) (sym : B r)
    (closed : meets d) {kind : Property W I} (ok : d kind) (w : W) :
    d (qualified d p kind) ∧
    (p (qualified d p kind) w ↔ p kind w) ∧
    (p kind w ↔ ex (qualified d p kind) w) ∧
    (p kind w → box r (ex (qualified d p kind)) w) := by
  have existsG : ∀ u, ex (god d p) u := by
    intro u
    obtain ⟨v, e⟩ := serial sc u
    obtain ⟨x, _, g⟩ := necessary sc sym v u (sym u v e)
    exact ⟨x, g⟩
  have rep : ∀ q, d q → (p q w ↔ ex (qualified d p q) w) := by
    intro q allowed
    constructor
    · intro h
      obtain ⟨x, g⟩ := existsG w
      exact ⟨x, g, g _ allowed h⟩
    · rintro ⟨_, g, k⟩
      exact Classical.byContradiction fun h =>
        g _ (sc.complements _ allowed) (sc.a1b _ allowed w h) k
  have yes := qualifies closed sc ok
  refine ⟨yes, ?_, rep kind ok, ?_⟩
  · rw [rep _ yes, rep kind ok]
    exact ⟨fun ⟨x, _, k⟩ => ⟨x, k⟩, fun ⟨x, k⟩ => ⟨x, k.1, k⟩⟩
  · intro land v e
    obtain ⟨x, g⟩ := existsG v
    exact ⟨x, g, g _ ok (sc.a4 _ ok w land v e)⟩

/-- A rigid tag on the first bearer lies outside the swapping range.
Even if the raw positivity function returns true, recurrence fails. -/
theorem island_limit :
    ¬ symmetric still ∧ pointed id still true ∧
    ex (qualified symmetric (pointed id) still) true ∧
    ¬ ex (qualified symmetric (pointed id) still) false ∧
    (∀ w, ex (neg swap) w ∧ ¬ pointed id (neg swap) w) := by
  refine ⟨fun h => Bool.noConfusion ((h true true).mp rfl), rfl,
    ⟨true, (flip_g _ _).mpr rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨_, g, rfl⟩
    exact Bool.noConfusion ((flip_g _ _).mp g)
  · intro w
    exact ⟨⟨!w, by cases w <;> simp [neg, Logic.Scott.neg, swap]⟩, fun h => h rfl⟩

/-! ## Kant -/

/-- Keep the range, population, accessibility and A5 fixed. Switch from
a designated individual to majority. This changes the interpretation of
positivity while keeping the defining clause for Godlikeness. -/
theorem cancellation :
    Postulates fixed everywhere allR (pointed (fun _ => Three.a)) ∧
    valid (box allR (ex (god fixed (pointed (fun _ => Three.a))))) ∧
    Background fixed allR tally ∧ valid (tally (nec fixed everywhere allR)) ∧
    ¬ valid (tally (god fixed tally)) ∧ (∀ w, ¬ ex (god fixed tally) w) := by
  have sc := rigid_range Three.a ser_all
  exact ⟨sc, fun _ _ _ => ⟨Three.a, fun _ _ h => h⟩, hearing.1, hearing.2.1,
    hearing.2.2.2.1, fun _ ⟨x, g⟩ => tally_empty x _ g⟩

open Kant.Determination in
/-- Admitting each projection that says someone has an admitted property
makes every individual's essences recur. -/
theorem no_division (sc : Postulates d everywhere r p) (sym : B r) (projection : anonymous d)
    (c : Property W I) (w : W) : ¬ divides r everywhere c (nec d everywhere r) w := by
  rintro ⟨_, v, x, _, _, _, missing⟩
  exact missing (all_bearers sc sym projection x v)

open Kant.Determination in
theorem god_no_division (sc : Postulates d everywhere r p) (w : W) :
    ¬ divides r everywhere (god d p) (nec d everywhere r) w := by
  rintro ⟨_, v, _, _, _, g, missing⟩
  exact missing (g _ sc.necAllowed (sc.a5 v))

theorem rigid_projects :
    anonymous (EdgeRigid allR (I := Bool)) := by
  intro q h _ w v edge
  exact ⟨fun ⟨x, t⟩ => ⟨x, (h x w v edge).mp t⟩,
    fun ⟨x, t⟩ => ⟨x, (h x w v edge).mpr t⟩⟩

open Kant.Determination in
/-- Compare all present individuals in two restricted models of the same
symmetric frame with the same positivity rule. Only the first permits a division.
Even there, this test cannot distinguish two Godlike individuals. -/
theorem determination :
    Postulates D everywhere allR (pointed A) ∧ ¬ anonymous D ∧
    divides allR everywhere everywhere (nec D everywhere allR) true ∧
    ¬ divides allR everywhere (god D (pointed A)) (nec D everywhere allR) true ∧
    Postulates (EdgeRigid allR) everywhere allR (pointed A) ∧
    anonymous (EdgeRigid allR (I := Bool)) ∧
    ¬ divides allR everywhere everywhere (nec (EdgeRigid allR (I := Bool)) everywhere allR) true := by
  have split : divides allR everywhere everywhere (nec D everywhere allR) true :=
    ⟨⟨true, true, trivial, trivial, trivial, restricted.a5 true⟩,
      ⟨true, false, trivial, trivial, trivial, without_projection.2.2⟩⟩
  exact ⟨restricted, fun a => no_division restricted sym_all a everywhere true split,
    split, god_no_division restricted true, rigid_range true ser_all, rigid_projects,
    no_division (rigid_range true ser_all) sym_all rigid_projects everywhere true⟩

/-! ## Cleanthes -/

/-- A5 is equivalent to the absence of any accessible empty situation
under the other restricted postulates, independently of modal collapse. -/
theorem denial (s : Prior d r p) (sym : B r) :
    valid (p (nec d everywhere r)) ↔ ∀ w, ¬ Hume.Gap (r w) (god d p) := by
  rw [fifth_iff s sym]
  constructor
  · rintro h w ⟨v, e, empty⟩
    obtain ⟨x, _, g⟩ := h w v e
    exact empty ⟨x, g⟩
  · intro none w v e
    have h : ex (god d p) v := Classical.byContradiction fun empty => none w ⟨v, e, empty⟩
    obtain ⟨x, g⟩ := h
    exact ⟨x, trivial, g⟩

/-- Properties may discriminate worlds, yet cannot separate individuals
inside a world. Positivity is evaluated at the second world. -/
def byWorld : Domain Bool Bool := fun q => ∀ w x y, q x w ↔ q y w
def second : Positive Bool Bool := fun q _ => q true true

theorem empty_world :
    Prior byWorld allR second ∧ meets byWorld ∧ ¬ (∀ q, byWorld q) ∧
    ex (god byWorld second) true ∧ Hume.Gap (allR true) (god byWorld second) ∧
    ¬ valid (second (nec byWorld everywhere allR)) := by
  have g : ∀ x w, god byWorld second x w ↔ w = true := by
    intro x w
    exact ⟨fun h => h (fun _ u => u = true) (fun _ _ _ => Iff.rfl) rfl,
      by rintro rfl q ok h; exact (ok true true x).mp h⟩
  have no : ∀ x w, ¬ nec byWorld everywhere allR x w := by
    intro x w n
    have point : essence byWorld everywhere allR (fun _ v => v = w) x w := by
      refine ⟨rfl, ?_⟩
      rintro q h atX _ _ y _ rfl
      exact (h _ x y).mp atX
    obtain ⟨_, _, bad⟩ := n _ (fun _ _ _ => Iff.rfl) point (!w) trivial
    cases w <;> cases bad
  have prior : Prior byWorld allR second :=
    ⟨fun _ h w x y => not_congr (h w x y),
      fun w x y => (g x w).trans (g y w).symm, fun w x y => iff_of_false (no x w) (no y w),
      fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ _ h imp => imp true trivial true trivial h,
      fun _ => (g true true).mpr rfl, fun _ _ _ h _ _ => h⟩
  refine ⟨prior, ?_, fun all => Bool.noConfusion ((all still true true false).mp rfl),
    ⟨true, (g true true).mpr rfl⟩, ⟨false, trivial, ?_⟩, fun h => no true true (h true)⟩
  · intro _ ok w x y
    exact ⟨fun t q a => (ok q a w x y).mp (t q a), fun t q a => (ok q a w x y).mpr (t q a)⟩
  · exact fun ⟨x, h⟩ => Bool.noConfusion ((g x false).mp h)

open Distinguishability in
/-- The same range separates individuals within either world and admits
existential projections. Each individual loses the role across an edge.
Closure under freezing a parameter would exclude this very example. -/
theorem separate_loss :
    Postulates symmetric everywhere allR (pointed id) ∧
    one turning ∧ t3 turning ∧ ¬ external turning ∧ ¬ ParamClosed symmetric ∧
    (∀ w, Hume.Separate (allR w) (god symmetric (pointed id))) ∧
    (∀ w, ¬ Hume.Gap (allR w) (god symmetric (pointed id))) := by
  refine ⟨flip_model, separation turning turning_ok.1.2, core base turning trivial,
    no_external, flip_open.2.2, ?_, ?_⟩
  · intro w x
    exact ⟨!x, trivial, fun g => by
      have eq := (flip_g x (!x)).mp g
      cases x <;> cases eq⟩
  · rintro _ ⟨v, _, empty⟩
    exact empty ⟨v, (flip_g v v).mpr rfl⟩

theorem fixed_parameter (sc : Postulates d everywhere r p) (sym : B r)
    (close : ParamClosed d) (w : W) :
    ¬ Hume.Separate (r w) (god d p) := by
  obtain ⟨v, e⟩ := serial sc w
  obtain ⟨x, _, g⟩ := necessary sc sym v w (sym _ _ e)
  intro loss
  obtain ⟨u, edge, gone⟩ := loss x
  exact gone ((param_forces sc sym close _ sc.godAllowed x w u edge).mp g)

end Philosophy.Critiques.Ontological.Restricted
end
