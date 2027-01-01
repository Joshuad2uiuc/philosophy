module

public import Std
public import Philosophy.Logic.Relational

/-!
# Fitch — The knowability paradox

If every truth is knowable, must every truth be known?
-/

@[expose] public section
namespace Philosophy.Arguments.Knowability

/-!
# What becomes unknowable?

Part I keeps the epistemic operator abstract. Part II tests the scope of
the quantifiers and the closure conditions. Part III interprets a language
with two modalities over an information preorder. Part IV checks deduction
rules. Part V studies a change of information. No inference from a person's present ignorance to their perpetual
ignorance is used.
-/

namespace Reconstruction

abbrev Assertion (W : Type) := W → Prop
abbrev Operator (W : Type) := Assertion W → Assertion W
abbrev Relation (W : Type) := W → W → Prop

variable {W : Type}

def both (p q : Assertion W) : Assertion W := fun x => p x ∧ q x
def deny (p : Assertion W) : Assertion W := fun x => ¬ p x
def box (r : Relation W) (p : Assertion W) : Assertion W :=
  Logic.Relational.box r p
def dia (r : Relation W) (p : Assertion W) : Assertion W :=
  Logic.Relational.dia r p

def moore (k : Operator W) (p : Assertion W) : Assertion W :=
  both p (deny (k p))

def KP (d : Relation W) (k : Operator W) (x : W) : Prop :=
  ∀ p, p x → dia d (k p) x
def OP (k : Operator W) (x : W) : Prop :=
  ∀ p, p x → k p x

def Ignorance (k : Operator W) (x : W) : Prop :=
  ∃ p, p x ∧ ¬ k p x
def Unknowable (d : Relation W) (k : Operator W) (x : W) : Prop :=
  ∃ p, p x ∧ ¬ dia d (k p) x

def Factive (k : Operator W) (x : W) : Prop :=
  ∀ p, k p x → p x
def Project (k : Operator W) (x : W) : Prop :=
  ∀ p q, k (both p q) x → k p x ∧ k q x
def Regular (k : Operator W) (x : W) : Prop :=
  Factive k x ∧ Project k x

/-- Only the worlds reachable from the point of evaluation matter. -/
def AtTargets (d : Relation W) (k : Operator W) (x : W) : Prop :=
  ∀ y, d x y → Regular k y

theorem box_project (r : Relation W) (x : W) : Project (box r) x := by
  intro p q h
  exact ⟨fun y hxy => (h y hxy).1, fun y hxy => (h y hxy).2⟩

theorem box_regular (r : Relation W) (x : W) (h : r x x) : Regular (box r) x :=
  ⟨fun _ hp => hp x h, box_project r x⟩

section Core
variable {x : W} {k : Operator W} {d : Relation W}

/-- The two specific implications used in the standard proof. -/
theorem excluded (p : Assertion W)
    (project : k (moore k p) x → k p x)
    (truth : k (moore k p) x → ¬ k p x) : ¬ k (moore k p) x :=
  fun h => truth h (project h)

/-- Fitch's conjunction, using projection and factivity of the right conjunct. -/
theorem at_point (h : Regular k x) (p : Assertion W) : ¬ k (moore k p) x :=
  excluded p (fun hx => (h.2 _ _ hx).1)
    (fun hx => h.1 _ (h.2 _ _ hx).2)

/-- The modal step does not require knowledge of the epistemic principles. -/
theorem fitch1 (h : AtTargets d k x) (p : Assertion W) :
    box d (deny (k (moore k p))) x :=
  fun y hxy => at_point (h y hxy) p

theorem impossible (h : AtTargets d k x) (p : Assertion W) :
    ¬ dia d (k (moore k p)) x := by
  rintro ⟨y, hxy, hy⟩
  exact fitch1 h p y hxy hy

theorem fitch2 (h : AtTargets d k x) (p : Assertion W) (hp : p x) (hn : ¬ k p x) :
    moore k p x ∧ box d (deny (k (moore k p))) x :=
  ⟨⟨hp, hn⟩, fitch1 h p⟩

/-- Theorem 5 in the abstract reading. The new witness is the conjunction. -/
theorem from_ignorance (h : AtTargets d k x) :
    Ignorance k x → Unknowable d k x := by
  rintro ⟨p, hp, hn⟩
  have hq := fitch2 h p hp hn
  exact ⟨moore k p, hq.1, fun ⟨y, hxy, hy⟩ => hq.2 y hxy hy⟩

theorem reverse_ignorance (hd : d x x) :
    Unknowable d k x → Ignorance k x := by
  rintro ⟨p, hp, hn⟩
  exact ⟨p, hp, fun hk => hn ⟨x, hd, hk⟩⟩

/-- One instance of knowability suffices for the weak conclusion about p. -/
theorem one_instance (h : AtTargets d k x) (p : Assertion W)
    (inst : moore k p x → dia d (k (moore k p)) x) :
    p x → ¬ ¬ k p x :=
  fun hp hn => impossible h p (inst ⟨hp, hn⟩)

/-- Stability at this claim of knowledge suffices to finish the reductio route. -/
theorem stable_step (h : AtTargets d k x) (p : Assertion W)
    (inst : moore k p x → dia d (k (moore k p)) x)
    (stable : (¬ ¬ k p x) → k p x) : p x → k p x :=
  fun hp => stable (one_instance h p inst hp)

/-- Classical elimination of double negation. KP is required only at x. -/
theorem collapse (h : AtTargets d k x) (kp : KP d k x) : OP k x :=
  fun p => stable_step h p (kp _) Classical.byContradiction

theorem local_equivalence (h : AtTargets d k x) (hd : d x x) :
    KP d k x ↔ OP k x :=
  ⟨collapse h, fun op p hp => ⟨x, hd, op p hp⟩⟩

/-- Extensionality matters. On predicates, projection yields upward closure
    because p and (p ∧ q) denote the same predicate whenever p entails q. -/
theorem upward (pr : Project k x) (p q : Assertion W)
    (entails : ∀ y, p y → q y) (hp : k p x) : k q x := by
  have eq : p = both p q := by
    funext y
    exact propext ⟨fun hy => ⟨hy, entails y hy⟩, fun hy => hy.1⟩
  have hboth : k (both p q) x := eq ▸ hp
  exact (pr p q hboth).2

/-- A singleton truth names the evaluation world. Factivity forces the
    witness for its knowability to be that very world. -/
theorem singleton_step (h : AtTargets d k x)
    (inst : dia d (k (fun y => y = x)) x) : d x x ∧ OP k x := by
  obtain ⟨y, hxy, hk⟩ := inst
  have eq : y = x := (h y hxy).1 _ hk
  subst y
  exact ⟨hxy, fun p hp => upward (h x hxy).2 (fun z => z = x) p (fun _ he => he.symm ▸ hp) hk⟩

/-- This route avoids classical double-negation elimination at the price
    of unrestricted predicate quantification and extensional identity. -/
theorem full_range_iff (h : AtTargets d k x) : KP d k x ↔ d x x ∧ OP k x :=
  ⟨fun kp => singleton_step h (kp _ rfl),
   fun ⟨refl, op⟩ p hp => ⟨x, refl, op p hp⟩⟩

/-- A restricted principle yields weak omniscience for every claim whose
    corresponding Moore conjunction belongs to the range of substitution. -/
theorem restricted (h : AtTargets d k x) (allowed : Assertion W → Prop)
    (rkp : ∀ p, allowed p → p x → dia d (k p) x)
    (p : Assertion W) (included : allowed (moore k p)) : p x → ¬ ¬ k p x :=
  one_instance h p (rkp _ included)

end Core

/-! Agents and times. Worlds are complete histories, so a dated claim is a
fixed proposition on those histories. The index type is constant across them. -/

section Indices
variable {I A T : Type}

def someIndex (family : I → Operator W) : Operator W :=
  fun p x => ∃ i, family i p x

theorem aggregate_regular (family : I → Operator W) (x : W)
    (h : ∀ i, Regular (family i) x) : Regular (someIndex family) x := by
  constructor
  · rintro p ⟨i, hi⟩
    exact (h i).1 p hi
  · rintro p q ⟨i, hi⟩
    have hboth := (h i).2 p q hi
    exact ⟨⟨i, hboth.1⟩, ⟨i, hboth.2⟩⟩

/-- Under full predicate quantification, the same index handles every truth
    at x. This is a consequence of the representation, not a quantifier swap
    licensed for arbitrary propositions. -/
theorem single_knower (family : I → Operator W) (d : Relation W) (x : W)
    (h : ∀ i, AtTargets d (family i) x) (kp : KP d (someIndex family) x) :
    d x x ∧ ∃ i, OP (family i) x := by
  obtain ⟨y, hy, i, hi⟩ := kp (fun z => z = x) rfl
  have step := singleton_step (h i) ⟨y, hy, hi⟩
  exact ⟨step.1, i, step.2⟩

/-- Indexed form with the existential quantifier over indices inside each history. -/
theorem group (family : I → Operator W) (d : Relation W) (x : W)
    (h : ∀ i, AtTargets d (family i) x)
    (unknown : ∃ p, p x ∧ ∀ i, ¬ family i p x) :
    ∃ q, q x ∧ ∀ i, ¬ dia d (family i q) x := by
  obtain ⟨p, hp, hn⟩ := unknown
  have reg : AtTargets d (someIndex family) x :=
    fun y hxy => aggregate_regular family y (fun i => h i y hxy)
  have ign : Ignorance (someIndex family) x :=
    ⟨p, hp, fun ⟨i, hi⟩ => hn i hi⟩
  obtain ⟨q, hq, hu⟩ := from_ignorance reg ign
  refine ⟨q, hq, ?_⟩
  rintro i ⟨y, hxy, hy⟩
  exact hu ⟨y, hxy, i, hy⟩

/-- A single agent, reading non-omniscience over the indicated time range. -/
theorem fitch4 (family : A → T → Operator W) (a : A) (d : Relation W) (x : W)
    (h : ∀ t, AtTargets d (family a t) x)
    (unknown : ∃ p, p x ∧ ∀ t, ¬ family a t p x) :
    ∃ q, q x ∧ ∀ t, ¬ dia d (family a t q) x :=
  group (family a) d x h unknown

/-- One and the same q for every agent at every time. -/
theorem fitch5 (family : A → T → Operator W) (d : Relation W) (x : W)
    (h : ∀ a t, AtTargets d (family a t) x)
    (unknown : ∃ p, p x ∧ ∀ a t, ¬ family a t p x) :
    ∃ q, q x ∧ ∀ a t, ¬ dia d (family a t q) x := by
  obtain ⟨p, hp, hn⟩ := unknown
  obtain ⟨q, hq, hu⟩ := group (fun i : A × T => family i.1 i.2) d x
    (fun i => h i.1 i.2) ⟨p, hp, fun i => hn i.1 i.2⟩
  exact ⟨q, hq, fun a t => hu (a, t)⟩

end Indices

/-! Part II. Separating scope, closure, and expressive resources. -/
namespace Tests

def universal : Relation W := fun _ _ => True
def yes : Assertion Bool := fun x => x = true

/-- The early relation hides the fact. The late relation reveals it. -/
def dated (late : Bool) : Operator Bool :=
  box (fun x y => late = true → x = y)

theorem dated_regular (t x : Bool) : Regular (dated t) x :=
  box_regular _ _ (fun _ => rfl)

theorem earlier_ignorance :
    moore (dated false) yes true ∧
    ¬ dia universal (dated false (moore (dated false) yes)) true ∧
    dated true (moore (dated false) yes) true ∧
    OP (someIndex dated) true := by
  have h : moore (dated false) yes true := by
    refine ⟨rfl, ?_⟩
    intro hk
    exact Bool.noConfusion (hk false (fun bad => Bool.noConfusion bad))
  have learn : OP (dated true) true := by
    intro p hp y he
    exact (he rfl) ▸ hp
  exact ⟨h, impossible (fun y _ => dated_regular false y) yes,
    learn _ h, fun p hp => ⟨true, learn p hp⟩⟩

/-- Each of two observers sees one independent bit. -/
def firstBit : Assertion (Bool × Bool) := fun w => w.1 = true
def secondBit : Assertion (Bool × Bool) := fun w => w.2 = true
def partialView : Bool → Operator (Bool × Bool)
  | false => box (fun x y => x.1 = y.1)
  | true => box (fun x y => x.2 = y.2)

theorem separate_observers :
    (∀ x, Regular (someIndex partialView) x) ∧
    someIndex partialView firstBit (true, true) ∧
    someIndex partialView secondBit (true, true) ∧
    ¬ someIndex partialView (both firstBit secondBit) (true, true) := by
  refine ⟨?_, ⟨false, fun _ h => h.symm⟩, ⟨true, fun _ h => h.symm⟩, ?_⟩
  · intro x
    apply aggregate_regular
    intro i
    cases i <;> exact box_regular _ _ rfl
  · rintro ⟨i, hi⟩
    cases i
    · exact Bool.noConfusion (hi (true, false) rfl).2
    · exact Bool.noConfusion (hi (false, true) rfl).1

def aboutOneBit (p : Assertion (Bool × Bool)) : Prop :=
  ∃ f : Assertion Bool, p = (fun w => f w.1) ∨ p = (fun w => f w.2)

/-- If the range contains claims about each separate bit only, all the
    eligible truths are known by someone without a common knower. -/
theorem divided_labour :
    let w := (true, true)
    (∀ p, aboutOneBit p → p w → someIndex partialView p w) ∧
    ¬ ∃ i, ∀ p, aboutOneBit p → p w → partialView i p w := by
  constructor
  · rintro p ⟨f, rfl | rfl⟩ h
    · refine ⟨false, ?_⟩
      intro y hy
      exact hy ▸ h
    · refine ⟨true, ?_⟩
      intro y hy
      exact hy ▸ h
  · rintro ⟨i, hi⟩
    cases i
    · exact Bool.noConfusion (hi secondBit ⟨yes, Or.inr rfl⟩ rfl (true, false) rfl)
    · exact Bool.noConfusion (hi firstBit ⟨yes, Or.inl rfl⟩ rfl (false, true) rfl)

/-- Everyone's ignorance is consistent with regular epistemic operators,
    nonempty agent and time domains, and a universal possibility relation. -/
theorem group_witness :
    (∃ p, p true ∧ ∀ (_ : Bool) (_ : Bool), ¬ box universal p true) ∧
    (∃ q, q true ∧ ∀ (_ : Bool) (_ : Bool), ¬ dia universal (box universal q) true) := by
  have hi : ∃ p, p true ∧ ∀ (_ : Bool) (_ : Bool), ¬ box universal p true :=
    ⟨yes, rfl, fun _ _ hk => Bool.noConfusion (hk false True.intro)⟩
  exact ⟨hi, fitch5 (fun (_ _ : Bool) => box universal) universal true
    (fun _ _ y _ => box_regular _ y True.intro) hi⟩

/-- Local sufficiency does not license a change of evaluation point. -/
def oneClear (x y : Bool) : Prop := x = true → x = y
theorem local_not_global :
    (∀ x, Regular (box oneClear) x) ∧
    KP universal (box oneClear) true ∧ ¬ KP universal (box oneClear) false := by
  have reg : ∀ x, Regular (box oneClear) x := fun x => box_regular _ _ (fun _ => rfl)
  refine ⟨reg, ?_, ?_⟩
  · intro p hp
    exact ⟨true, True.intro, fun _ hy => (hy rfl) ▸ hp⟩
  · intro kp
    have know := collapse (fun y _ => reg y) kp (fun x => x = false) rfl
    exact Bool.noConfusion (know true (fun h => Bool.noConfusion h))

/-- A world with no possible successors blocks the converse even for perfect knowledge. -/
theorem no_possibilities :
    OP (box Eq) true ∧ ¬ KP (fun _ _ => False) (box Eq) true := by
  refine ⟨fun _ hp _ h => h ▸ hp, ?_⟩
  intro h
  obtain ⟨_, no, _⟩ := h yes rfl
  exact no

/-- Alternative beliefs swap the two states. The operator projects, but fails factivity. -/
def swap (x y : Bool) : Prop := y = !x

theorem without_factivity :
    (∀ x, Project (box swap) x) ∧
    (∀ x, KP universal (box swap) x) ∧
    Ignorance (box swap) true ∧ ¬ Factive (box swap) true := by
  refine ⟨box_project swap, ?_, ⟨yes, rfl, fun h => Bool.noConfusion (h false rfl)⟩, ?_⟩
  · intro x p hp
    refine ⟨!x, True.intro, ?_⟩
    intro y hy
    have eq : y = x := hy.trans (Bool.not_not x)
    exact eq.symm ▸ hp
  · intro hf
    exact Bool.noConfusion (hf (fun x => x = false) (fun _ h => h))

/-- At the root every alternative is open. At the other point the subject
    mistakes the root for the only epistemic possibility. -/
def onlyHere (x y : Bool) : Prop := x = false → y = true

theorem actual_regular_insufficient :
    Regular (box onlyHere) true ∧ KP universal (box onlyHere) true ∧
    Ignorance (box onlyHere) true ∧ ¬ AtTargets universal (box onlyHere) true := by
  refine ⟨box_regular _ _ (fun _ => rfl), ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨false, True.intro, ?_⟩
    intro y hy
    exact (hy rfl).symm ▸ hp
  · exact ⟨yes, rfl, fun hk => Bool.noConfusion (hk false (fun bad => Bool.noConfusion bad))⟩
  · intro reg
    exact Bool.noConfusion ((reg false True.intro).1 yes (fun _ h => h rfl))

/-- At the root an assertion true also at the second point is recognized
    only if it holds at the third. All necessary truths are recognized. -/
inductive Point where | root | second | third
def selective : Operator Point :=
  fun p x => p x ∧ (x = .root → p .second → p .third)
def pair : Assertion Point := fun x => x = .root ∨ x = .second

theorem without_projection :
    (∀ x, Factive selective x) ∧
    (∀ p : Assertion Point, (∀ y, p y) → ∀ x, selective p x) ∧
    (∀ x, KP universal selective x) ∧
    Ignorance selective .root ∧ ¬ Project selective .root := by
  have unknown : ¬ selective pair .root := by
    intro h
    rcases h.2 rfl (Or.inr rfl) with h | h <;> cases h
  refine ⟨fun _ _ h => h.1, fun _ hp x => ⟨hp x, fun _ _ => hp _⟩, ?_,
    ⟨pair, Or.inl rfl, unknown⟩, ?_⟩
  · intro x p hp
    by_cases hs : p .second
    · exact ⟨.second, True.intro, hs, fun h => nomatch h⟩
    · exact ⟨x, True.intro, hp, fun _ h => False.elim (hs h)⟩
  · intro pr
    have h : selective (both pair (fun x => x = .root)) .root :=
      ⟨⟨Or.inl rfl, rfl⟩, fun _ h => nomatch h.2⟩
    exact unknown (pr _ _ h).1

end Tests

/-! Varying domains of agents or agent-time pairs. The outer possibility
    can allow a new knower. The inner quantifier either ranges over that
    history's domain or remains restricted to actual individuals. -/
namespace Domains
variable {I : Type}

def present (live : W → I → Prop) (family : I → Operator W) : Operator W :=
  fun p w => ∃ i, live w i ∧ family i p w

def actual (live : W → I → Prop) (x : W) (family : I → Operator W) : Operator W :=
  present (fun w i => live x i ∧ live w i) family

theorem present_regular (live : W → I → Prop) (family : I → Operator W) (w : W)
    (h : ∀ i, live w i → Regular (family i) w) :
    Regular (present live family) w := by
  constructor
  · rintro p ⟨i, hi, hk⟩
    exact (h i hi).1 p hk
  · rintro p q ⟨i, hi, hk⟩
    have pair := (h i hi).2 p q hk
    exact ⟨⟨i, hi, pair.1⟩, ⟨i, hi, pair.2⟩⟩

/-- Both quantifiers track the local domain, which can vary freely. -/
theorem varying (d : Relation W) (live : W → I → Prop) (family : I → Operator W)
    (x : W) (h : ∀ y, d x y → ∀ i, live y i → Regular (family i) y) (p : Assertion W) :
    ¬ dia d (present live family (moore (present live family) p)) x :=
  impossible (fun y hy => present_regular live family y (h y hy)) p

/-- With the inner quantifier restricted to actual individuals, only a newcomer
    could know the resulting conjunction. -/
theorem newcomer (d : Relation W) (live : W → I → Prop) (family : I → Operator W)
    (x : W) (h : ∀ y, d x y → ∀ i, live y i → Regular (family i) y) (p : Assertion W)
    (y : W) (hy : d x y) (i : I) (hi : live y i)
    (hk : family i (moore (actual live x family) p) y) : ¬ live x i := by
  have reg := h y hy i hi
  have q : moore (actual live x family) p y := reg.1 _ hk
  exact fun earlier => q.2 ⟨i, ⟨earlier, hi⟩, (reg.2 _ _ hk).1⟩

/-- The epistemic relations can vary, but the two domains and D are fixed.
    Knowledge uses an equivalence relation for each potential observer.
    The rigid conjunction must be true here and knowable elsewhere. -/
def CanSeparate (d : Relation W) (live : W → I → Prop) (x : W) : Prop :=
  ∃ e : I → Relation W, (∀ i, Equivalence (e i)) ∧
    ∃ p : Assertion W,
      let family := fun i => box (e i)
      let q := moore (actual live x family) p
      q x ∧ dia d (present live family q) x ∧
        ¬ dia d (present live family (moore (present live family) p)) x

/-- Exact condition for a separation. A proposition true at both the actual and
    witnessing histories can be unknown at the first only if a third history
    permits falsity. Conversely, let a newcomer distinguish all histories and let
    the original observers distinguish none. -/
theorem criterion (d : Relation W) (live : W → I → Prop) (x : W) (inh : ∃ a, live x a) :
    CanSeparate d live x ↔
      ∃ y i z, d x y ∧ live y i ∧ ¬ live x i ∧ z ≠ x ∧ z ≠ y := by
  constructor
  · rintro ⟨e, he, p, hx, ⟨y, hy, i, hi, hk⟩, _⟩
    let family := fun j => box (e j)
    have reg : ∀ v, d x v → ∀ j, live v j → Regular (family j) v :=
      fun v _ j _ => box_regular _ _ ((he j).refl v)
    have fresh := newcomer d live family x reg p y hy i hi hk
    obtain ⟨a, ha⟩ := inh
    have missing : ¬ ∀ u, p u :=
      fun all => hx.2 ⟨a, ⟨ha, ha⟩, fun u _ => all u⟩
    obtain ⟨z, hz⟩ := Classical.not_forall.mp missing
    exact ⟨y, i, z, hy, hi, fresh, fun h => hz (h.symm ▸ hx.1),
      fun h => hz (h.symm ▸ (hk y ((he i).refl y)).1)⟩
  · rintro ⟨y, i, z, hy, hi, fresh, zx, zy⟩
    let e : I → Relation W := fun j u v => j = i → u = v
    have he : ∀ j, Equivalence (e j) :=
      fun _ => ⟨fun _ _ => rfl, fun h hji => (h hji).symm,
        fun h g hji => (h hji).trans (g hji)⟩
    let family := fun j => box (e j)
    let p : Assertion W := fun v => v = x ∨ v = y
    have unknown (v : W) : ¬ actual live x family p v := by
      rintro ⟨j, ⟨hj, _⟩, h⟩
      have edge : e j v z := fun eq => False.elim (fresh (eq ▸ hj))
      exact (h z edge).elim zx zy
    have reg : ∀ v, d x v → ∀ j, live v j → Regular (family j) v :=
      fun v _ j _ => box_regular _ _ ((he j).refl v)
    refine ⟨e, he, p, ⟨Or.inl rfl, unknown x⟩, ⟨y, hy, i, hi, ?_⟩,
      varying d live family x reg p⟩
    intro u hu
    exact ⟨Or.inr (hu rfl).symm, unknown u⟩

/-- The original observer exists everywhere. A second appears at one of
    the other two histories. Possibility is universal. -/
theorem three_histories :
    CanSeparate Tests.universal
      (fun (w : Tests.Point) (i : Bool) => i = false ∨ w = .second) .root := by
  apply (criterion _ _ _ ⟨false, Or.inl rfl⟩).mpr
  refine ⟨.second, true, .third, True.intro, Or.inr rfl, ?_, ?_, ?_⟩
  · rintro (h | h) <;> cases h
  · intro h
    cases h
  · intro h
    cases h

end Domains

namespace Scope

/-- D expresses what can vary. E expresses epistemic alternatives. -/
structure Inquiry (W : Type) where
  D : Relation W
  E : Relation W
  refl : ∀ x, D x x
  symm : ∀ {x y}, D x y → D y x
  trans : ∀ {x y z}, D x y → D y z → D x z
  fact : ∀ x, E x x
  resolve : ∀ x, ∃ y, D x y ∧ ∀ z, E y z → D x z

def Invariant (d : Relation W) (p : Assertion W) : Prop :=
  ∀ x y, d x y → p x → p y
def Strong (d : Relation W) (k : Operator W) (p : Assertion W) : Prop :=
  ∀ x, p x ↔ dia d (k p) x

/-- On this class of frames, the biconditional holds for exactly the
    propositions constant across the allowed changes in information. -/
theorem exact_range (m : Inquiry W) (p : Assertion W) :
    Strong m.D (box m.E) p ↔ Invariant m.D p := by
  constructor
  · intro h x y hxy hp
    obtain ⟨z, hxz, hz⟩ := (h x).mp hp
    exact (h y).mpr ⟨z, m.trans (m.symm hxy) hxz, hz⟩
  · intro h x
    constructor
    · intro hp
      obtain ⟨y, hxy, hr⟩ := m.resolve x
      exact ⟨y, hxy, fun z hyz => h x z (hr z hyz) hp⟩
    · rintro ⟨y, hxy, hk⟩
      exact h y x (m.symm hxy) (hk y (m.fact y))

/-- The positive-introspection argument only needs the reverse direction
    of the biconditional at Kp. Compare Brogaard and Salerno. -/
theorem introspection_step {d : Relation W} {k : Operator W} {p : Assertion W} {x : W}
    (forward : p x → dia d (k p) x)
    (backward : dia d (k (k p)) x → k p x)
    (introspection : ∀ y, d x y → k p y → k (k p) y) : p x → k p x := by
  intro hp
  obtain ⟨y, hxy, hk⟩ := forward hp
  exact backward ⟨y, hxy, introspection y hxy hk⟩

/-- State (f, b) keeps a fact f and a flag b indicating that it has been read. -/
abbrev State (F : Type) := F × Bool

variable {F : Type}

def alternatives (x y : State F) : Prop :=
  x.2 = y.2 ∧ (x.2 = true → x.1 = y.1)

def observation (F : Type) : Inquiry (State F) where
  D x y := x.1 = y.1
  E := alternatives
  refl _ := rfl
  symm h := h.symm
  trans h g := h.trans g
  fact _ := ⟨rfl, fun _ => rfl⟩
  resolve x := ⟨(x.1, true), rfl, fun _ h => h.2 rfl⟩

theorem epistemic_equivalence :
    Equivalence (alternatives (F := F)) := by
  constructor
  · exact (observation F).fact
  · intro x y h
    exact ⟨h.1.symm, fun hy => (h.2 (h.1.trans hy)).symm⟩
  · intro x y z h g
    exact ⟨h.1.trans g.1, fun hx => (h.2 hx).trans (g.2 (h.1.symm.trans hx))⟩

theorem introspective (p : Assertion (State F)) (w : State F) :
    box alternatives p w → box alternatives (box alternatives p) w :=
  fun h _ hw z hz => h z (epistemic_equivalence.trans hw hz)

/-- No finiteness, decidability, or fixed list of allowed factual contents. -/
theorem facts (p : Assertion F) :
    Strong (observation F).D (box alternatives) (fun w => p w.1) :=
  (exact_range (observation F) _).mpr (fun _ _ h hp => h ▸ hp)

def lit : Assertion (State Bool) := fun w => w.1 = true
def hidden : State Bool := (true, false)

theorem mystery :
    lit hidden ∧ ¬ box alternatives lit hidden ∧
    dia (observation Bool).D (box alternatives lit) hidden ∧
    ¬ dia (observation Bool).D (box alternatives (moore (box alternatives) lit)) hidden := by
  have h : ¬ box alternatives lit hidden := by
    intro hk
    exact Bool.noConfusion (hk (false, false) ⟨rfl, fun e => Bool.noConfusion e⟩)
  exact ⟨rfl, h, (facts (fun b : Bool => b = true) hidden).mp rfl,
    impossible (fun y _ => box_regular _ y ((observation Bool).fact y)) lit⟩

theorem restricted_separation :
    (∀ p, Invariant (observation Bool).D p → Strong (observation Bool).D (box alternatives) p) ∧
    (¬ OP (box alternatives) hidden) ∧
    (¬ KP (observation Bool).D (box alternatives) hidden) ∧
    (¬ Invariant (observation Bool).D (moore (box alternatives) lit)) ∧
    (¬ Invariant (observation Bool).D (box alternatives lit)) := by
  obtain ⟨hp, hn, hd, hm⟩ := mystery
  have hmoore : moore (box alternatives) lit hidden := ⟨hp, hn⟩
  refine ⟨fun p => (exact_range _ p).mpr, fun h => hn (h lit hp),
    fun h => hm (h _ hmoore), ?_, ?_⟩
  · intro hinv
    exact hm (((exact_range _ _).mpr hinv hidden).mp hmoore)
  · intro hinv
    have reverse := ((exact_range (observation Bool) _).mpr hinv hidden).mpr
    exact hn (introspection_step (fun _ => hd) reverse
      (fun y _ => introspective lit y) hp)

/-- Freezing evaluation at x makes actual truths constant in the epistemic
    alternatives. This tests only a rigid one-coordinate reading of actuality. -/
def frozen (x : W) (p : Assertion W) : Assertion W := fun _ => p x

theorem frozen_knowable (d e : Relation W) (x : W) (serial : ∃ y, d x y) :
    ∀ p : Assertion W, p x → dia d (box e (frozen x p)) x := by
  obtain ⟨y, hy⟩ := serial
  exact fun _ hp => ⟨y, hy, fun _ _ => hp⟩

theorem actuality_separation :
    (∀ p : Assertion (State Bool), p hidden →
      dia (observation Bool).D (box alternatives (frozen hidden p)) hidden) ∧
    (¬ KP (observation Bool).D (box alternatives) hidden) :=
  ⟨frozen_knowable _ _ _ ⟨hidden, rfl⟩, restricted_separation.2.2.1⟩

end Scope

/-! Part III. The semantic side of Maffezioli, Naibo and Negri (MNN).
    The order, epistemic relation and possibility relation are distinct.
    The argument checks arbitrary formulas and arbitrary persistent valuations. -/
namespace MNN

structure Frame (W : Type) where
  info : Relation W
  E : Relation W
  D : Relation W
  up : ∀ x, info x x
  chain : ∀ {x y z}, info x y → info y z → info x z
  monK : ∀ {x y z}, info x y → E y z → E x z
  monD : ∀ {x y z}, info x y → D x z → D y z

variable (m : Frame W)

structure Valuation where
  atom : Nat → Assertion W
  persistent : ∀ (n : Nat) {x y}, m.info x y → atom n x → atom n y

inductive Form where
  | letter (n : Nat)
  | bot
  | conj (A B : Form)
  | disj (A B : Form)
  | impl (A B : Form)
  | know (A : Form)
  | poss (A : Form)

open Form

def neg (A : Form) := impl A bot
def conundrum (A : Form) := conj A (neg (know A))
def canKnow (A : Form) := impl A (poss (know A))
def known (A : Form) := impl A (know A)
def weak (A : Form) := impl A (neg (neg (know A)))

/-- MNN Definition 3.11. Even a negation looks at every information extension. -/
def force (v : Valuation m) : Form → Assertion W
  | .letter n => v.atom n
  | .bot => fun _ => False
  | .conj A B => fun x => force v A x ∧ force v B x
  | .disj A B => fun x => force v A x ∨ force v B x
  | .impl A B => fun x => ∀ y, m.info x y → force v A y → force v B y
  | .know A => box m.E (force v A)
  | .poss A => dia m.D (force v A)

theorem persistence (v : Valuation m) (A : Form) {x y : W} (h : m.info x y) :
    force m v A x → force m v A y := by
  induction A with
  | letter n => exact v.persistent n h
  | bot => exact id
  | conj _ _ i j => exact fun hs => ⟨i hs.1, j hs.2⟩
  | disj _ _ i j => exact fun hs => Or.imp i j hs
  | impl _ _ _ _ => exact fun hs z hyz => hs z (m.chain h hyz)
  | know _ _ => exact fun hs z hyz => hs z (m.monK h hyz)
  | poss _ _ =>
    rintro ⟨z, hxz, hz⟩
    exact ⟨z, m.monD h hxz, hz⟩

def RefK := ∀ x, m.E x x
def RefD := ∀ x, m.D x x
def SymInfo := ∀ x y, m.info x y → m.info y x
def SerialE := ∀ x, ∃ y, m.E x y
def TransE := ∀ x y z, m.E x y → m.E y z → m.E x z

def Valid (schema : Form → Form) : Prop :=
  ∀ (v : Valuation m) (A : Form) (x : W), force m v (schema A) x

def KPFrame : Prop := ∀ x, ∃ y, m.D x y ∧ ∀ z, m.E y z → m.info x z
def KnowFrame : Prop := ∀ x y, m.E x y → m.info x y

def upset (x : W) : Valuation m where
  atom _ := m.info x
  persistent := by
    intro _ _ _ hxy hy
    exact m.chain hy hxy

/-- Proposition 5.12. Testing a principal upward-closed valuation suffices
    for necessity. Sufficiency holds for every formula, including nested modalities. -/
theorem kp_correspondence : Valid m canKnow ↔ KPFrame m := by
  constructor
  · intro valid x
    exact valid (upset m x) (letter 0) x x (m.up x) (m.up x)
  · intro fr v A _ x _ hx
    obtain ⟨y, hd, bridge⟩ := fr x
    exact ⟨y, hd, fun z he => persistence m v A (bridge z he) hx⟩

theorem op_correspondence : Valid m known ↔ KnowFrame m := by
  constructor
  · intro valid x
    exact valid (upset m x) (letter 0) x x (m.up x) (m.up x)
  · intro fr v A _ x _ hx y he
    exact persistence m v A (fr x y he) hx

/-- Semantic counterpart of Theorem 5.8, using only the Moore instance. -/
theorem weak_instance (f : RefK m) (v : Valuation m) (A : Form) (x : W)
    (inst : force m v (canKnow (conundrum A)) x) :
    force m v (neg (conundrum A)) x := by
  intro y hxy hy
  obtain ⟨z, _, hknow⟩ := inst y hxy hy
  have hnot : force m v (neg (know A)) z := (hknow z (f z)).2
  exact hnot z (m.up z) (fun t he => (hknow t he).1)

theorem weak_valid (f : RefK m) (valid : Valid m canKnow) : Valid m weak := by
  intro v A x y hxy hy z hyz hn
  have hno := weak_instance m f v A x (valid v (conundrum A) x)
  exact hno z (m.chain hxy hyz) ⟨persistence m v A hyz hy, hn⟩

/-- Semantic content of Proposition 5.14. Classical frames have symmetric
    information extension. No reflexivity of possibility is needed here. -/
theorem classical_know (classicalFrame : SymInfo m) (f : RefK m) (frame : KPFrame m) :
    KnowFrame m := by
  intro x y he
  obtain ⟨z, _, bridge⟩ := frame x
  exact bridge y (m.monK (classicalFrame x z (bridge z (f z))) he)

/-- Proposition 5.15, retaining the standing epistemic reflexivity assumption. -/
theorem classical_iff (sym : SymInfo m) (f : RefK m) (d : RefD m) :
    Valid m canKnow ↔ KnowFrame m := by
  refine ⟨fun kp => classical_know m sym f ((kp_correspondence m).mp kp), ?_⟩
  intro kn
  exact (kp_correspondence m).mpr (fun x => ⟨x, d x, kn x⟩)

theorem classical_collapse (sym : SymInfo m) (f : RefK m) (d : RefD m) :
    Valid m canKnow ↔ Valid m known :=
  (classical_iff m sym f d).trans (op_correspondence m).symm

/-- Proposition 5.16. Starting from Know, neither symmetry nor RefD is needed. -/
theorem coincide (f : RefK m) (kn : KnowFrame m) :
    ∀ x y, m.E x y ↔ m.info x y :=
  fun x y => ⟨kn x y, fun h => m.monK h (f y)⟩

/-- Semantic content of Proposition 5.17. Replace factivity by serial,
    transitive belief. This is valid independently of any proof calculus. -/
theorem belief_collapse (sym : SymInfo m) (ser : SerialE m) (tr : TransE m)
    (kp : Valid m canKnow) : Valid m known := by
  apply (op_correspondence m).mpr
  intro x y he
  obtain ⟨z, _, bridge⟩ := (kp_correspondence m).mp kp x
  obtain ⟨t, hzt⟩ := ser z
  have hty : m.E t y := m.monK (sym x t (bridge t hzt)) he
  exact bridge y (tr z t y hzt hty)

/-- If two points exhaust the domain, RefK and KP force OP even for
    asymmetric information. The resolvent, the base and an epistemically
    accessible counterexample would have to be three different points. -/
theorem lower_bound (two : ∀ x y z : W, x = y ∨ x = z ∨ y = z)
    (f : RefK m) (kp : Valid m canKnow) : Valid m known := by
  apply (op_correspondence m).mpr
  intro x z he
  obtain ⟨y, _, bridge⟩ := (kp_correspondence m).mp kp x
  rcases two x y z with h | h | h
  · subst y
    exact bridge z he
  · subst z
    exact m.up x
  · subst z
    exact bridge y (f y)

/-! MNN Proposition 5.13. x can gain information at y. A separate
    epistemic alternative z blocks immediate knowledge. The edge E x y
    is forced by monK and E y y. -/
namespace Three
inductive Node where | x | y | z
open Node

def le (a b : Node) : Prop := a = b ∨ a = x ∧ b = y
def ep (a b : Node) : Prop := a = b ∨ a = x
def learn : Node → Node | .x => .y | .y => .y | .z => .z

def sample : Frame Node where
  info := le
  E := ep
  D a b := b = learn a
  up _ := Or.inl rfl
  chain := by
    intro a b c hab hbc
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with h | ⟨h, _⟩
      · exact Or.inr ⟨rfl, h.symm⟩
      · cases h
  monK := by
    intro a b c hab hbc
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · exact Or.inr rfl
  monD := by
    intro a b c hab hac
    rcases hab with rfl | ⟨rfl, rfl⟩ <;> exact hac

/-- Only the epistemic arrows visible in the Proposition 5.13 diagram. -/
def drawn (a b : Node) : Prop :=
  (a = x ∧ b = z) ∨ (a = y ∧ b = y) ∨ (a = z ∧ b = z)

def closes (r : Relation Node) : Prop :=
  ∀ a b c, le a b → r b c → r a c

theorem literal_diagram : ¬ closes drawn := by
  intro h
  have hxy := h x y y (Or.inr ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rcases hxy with ⟨_, bad⟩ | ⟨bad, _⟩ | ⟨bad, _⟩ <;> cases bad

/-- The reflexive MonK-closure of the drawn epistemic relation is least
    by pointwise inclusion. No extra epistemic edges are chosen freely. -/
theorem least_completion :
    (∀ a b, drawn a b → ep a b) ∧
    (∀ a, ep a a) ∧ closes ep ∧
    ∀ r : Relation Node, (∀ a b, drawn a b → r a b) →
      (∀ a, r a a) → closes r → ∀ a b, ep a b → r a b := by
  refine ⟨?_, fun _ => Or.inl rfl, fun _ _ _ => sample.monK, ?_⟩
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  · rintro r contains refl closed a b (rfl | rfl)
    · exact refl _
    · cases b with
      | x => exact refl _
      | y => exact closed x y y (Or.inr ⟨rfl, rfl⟩) (refl _)
      | z => exact contains x z (Or.inl ⟨rfl, rfl⟩)

theorem bridge (a b : Node) (e : ep (learn a) b) : le a b := by
  cases a <;> rcases e with h | h
  · exact Or.inr ⟨rfl, h.symm⟩
  · cases h
  · exact Or.inl h
  · cases h
  · exact Or.inl h
  · cases h

theorem ref_k : RefK sample := fun _ => Or.inl rfl

theorem all_kp : Valid sample canKnow :=
  (kp_correspondence sample).mpr (fun a => ⟨learn a, rfl, bridge a⟩)

theorem no_back : ¬ le x z := by
  rintro (h | ⟨_, h⟩) <;> cases h

theorem fails_op : ¬ Valid sample known :=
  fun op => no_back ((op_correspondence sample).mp op x z (Or.inr rfl))

theorem intuitionistic_separation :
    RefK sample ∧ Valid sample canKnow ∧ Valid sample weak ∧ ¬ Valid sample known :=
  ⟨ref_k, all_kp, weak_valid sample ref_k all_kp, fails_op⟩

/-- Lack of a proof of Kp here is not a proof of intuitionistic negation. -/
theorem at_root :
    let v := upset sample x
    let p := letter 0
    force sample v p x ∧
    ¬ force sample v (know p) x ∧
    ¬ force sample v (neg (know p)) x ∧
    force sample v (neg (neg (know p))) x ∧
    force sample v (know p) y ∧
    ¬ force sample v (known p) x := by
  have h : force sample (upset sample x) (letter 0) x := sample.up x
  have no : ¬ force sample (upset sample x) (know (letter 0)) x :=
    fun k => no_back (k z (Or.inr rfl))
  have later : force sample (upset sample x) (know (letter 0)) y := bridge x
  exact ⟨h, no, fun hn => hn y (Or.inr ⟨rfl, rfl⟩) later,
    weak_valid sample ref_k all_kp _ _ x x (sample.up x) h, later,
    fun op => no (op x (sample.up x) h)⟩

/-- Strengthening possibility to universal accessibility keeps the separation. -/
def openFrame : Frame Node :=
  { sample with D := fun _ _ => True, monD := fun _ _ => True.intro }

theorem even_universal :
    RefK openFrame ∧ RefD openFrame ∧ Valid openFrame canKnow ∧
    ¬ Valid openFrame known :=
  ⟨ref_k, fun _ => True.intro,
    (kp_correspondence openFrame).mpr (fun a => ⟨learn a, True.intro, bridge a⟩),
    fun op => no_back ((op_correspondence openFrame).mp op x z (Or.inr rfl))⟩

end Three

/-! MNN §4, on weakening relational reflexivity. Do semantic principles
    still imply the literal coincidence of two accessibility relations? -/
namespace Weak

def WRefK := ∀ x, ∃ y, m.E x y ∧ m.info y x
def WRefD := ∀ x, ∃ y, m.D x y ∧ m.info x y

def fact (A : Form) := impl (know A) A
def actualPossible (A : Form) := impl A (poss A)

def fromAlternatives (x : W) : Valuation m where
  atom _ y := ∃ z, m.E x z ∧ m.info z y
  persistent := by
    rintro _ _ _ h ⟨z, hxz, hy⟩
    exact ⟨z, hxz, m.chain hy h⟩

theorem factivity_iff : Valid m fact ↔ WRefK m := by
  constructor
  · intro valid x
    exact valid (fromAlternatives m x) (letter 0) x x (m.up x)
      (fun z hxz => ⟨z, hxz, m.up z⟩)
  · intro f v A _ x _ h
    obtain ⟨y, he, hyx⟩ := f x
    exact persistence m v A hyx (h y he)

theorem actuality_iff : Valid m actualPossible ↔ WRefD m := by
  constructor
  · intro valid x
    exact valid (upset m x) (letter 0) x x (m.up x) (m.up x)
  · intro d v A _ x _ h
    obtain ⟨y, hd, hxy⟩ := d x
    exact ⟨y, hd, persistence m v A hxy h⟩

theorem semantic_collapse (sym : SymInfo m) (f : WRefK m) (d : WRefD m) :
    Valid m canKnow ↔ Valid m known := by
  refine (kp_correspondence m).trans (Iff.trans ?_ (op_correspondence m).symm)
  constructor
  · intro kp x z he
    obtain ⟨y, _, bridge⟩ := kp x
    obtain ⟨t, hyt, hty⟩ := f y
    have hxy := m.chain (bridge t hyt) hty
    exact bridge z (m.monK (sym x y hxy) he)
  · intro op x
    obtain ⟨y, hd, hxy⟩ := d x
    exact ⟨y, hd, fun z hyz => m.chain hxy (op y z hyz)⟩

theorem coincidence_if_separated
    (anti : ∀ x y, m.info x y → m.info y x → x = y)
    (f : WRefK m) (kn : KnowFrame m) : ∀ x y, m.E x y ↔ m.info x y := by
  apply coincide m _ kn
  intro x
  obtain ⟨y, he, hyx⟩ := f x
  have eq := anti x y (kn x y he) hyx
  exact eq.symm ▸ he

def duplicate : Frame Bool where
  info _ _ := True
  E _ y := y = true
  D _ _ := True
  up _ := True.intro
  chain _ _ := True.intro
  monK _ h := h
  monD _ _ := True.intro

/-- Two distinct points with identical persistent contents. Weak factivity
    preserves the truth-level result while the two relations can differ. -/
theorem unequal_relations :
    SymInfo duplicate ∧ RefD duplicate ∧ Valid duplicate fact ∧
    Valid duplicate canKnow ∧ Valid duplicate known ∧
    duplicate.info false false ∧ ¬ duplicate.E false false := by
  have f : WRefK duplicate := fun _ => ⟨true, rfl, True.intro⟩
  have s : SymInfo duplicate := fun _ _ _ => True.intro
  have d : WRefD duplicate := fun x => ⟨x, True.intro, True.intro⟩
  have op := (op_correspondence duplicate).mpr (fun _ _ _ => True.intro)
  exact ⟨s, fun _ => True.intro, (factivity_iff duplicate).mpr f,
    (semantic_collapse duplicate s f d).mpr op, op, True.intro, fun h => Bool.noConfusion h⟩

end Weak

end MNN

/-! Part IV. An explicit deduction system for the steps used here.
    Global principles and open hypotheses are distinct. The modal rule can
    lift a refutation only when there are no open local hypotheses.
    This is a small sound fragment, with no completeness claim. -/
namespace Deduction
open MNN MNN.Form

inductive Deriv (dne : Bool) (laws : Form → Prop) : List Form → Form → Prop
  | law {Γ A} : laws A → Deriv dne laws Γ A
  | premise {Γ A} : A ∈ Γ → Deriv dne laws Γ A
  | pair {Γ A B} : Deriv dne laws Γ A → Deriv dne laws Γ B →
      Deriv dne laws Γ (conj A B)
  | impIn {Γ A B} : Deriv dne laws (A :: Γ) B → Deriv dne laws Γ (impl A B)
  | applyImp {Γ A B} : Deriv dne laws Γ (impl A B) → Deriv dne laws Γ A →
      Deriv dne laws Γ B
  | leftK {Γ A B} : Deriv dne laws Γ (know (conj A B)) → Deriv dne laws Γ (know A)
  | rightK {Γ A B} : Deriv dne laws Γ (know (conj A B)) → Deriv dne laws Γ (know B)
  | fact {Γ A} : Deriv dne laws Γ (know A) → Deriv dne laws Γ A
  | liftRefutation {Γ A} : Deriv dne laws [] (neg A) → Deriv dne laws Γ (neg (poss A))
  | eliminate {Γ A} : dne = true → Deriv dne laws Γ (neg (neg A)) → Deriv dne laws Γ A

variable {dne : Bool} {laws : Form → Prop} {Γ : List Form} {A : Form}

def dneg (m : Frame W) (v : Valuation m) : Prop :=
  ∀ A x, force m v (neg (neg A)) x → force m v A x

theorem dneg_on_symmetric (m : Frame W) (v : Valuation m) (sym : SymInfo m) :
    dneg m v := by
  intro A x hx
  apply Classical.byContradiction
  intro hn
  exact hx x (m.up x) (fun y hxy hy => hn (persistence m v A (sym x y hxy) hy))

theorem sound (m : Frame W) (v : Valuation m) (f : RefK m)
    (hd : dne = true → dneg m v)
    (global : ∀ B, laws B → ∀ x, force m v B x)
    (proof : Deriv dne laws Γ A) :
    ∀ x, (∀ B, B ∈ Γ → force m v B x) → force m v A x := by
  induction proof with
  | law a => exact fun x _ => global _ a x
  | premise a => exact fun _ localH => localH _ a
  | pair _ _ i j => exact fun x h => ⟨i x h, j x h⟩
  | impIn _ i =>
    intro x h y hxy hy
    apply i y
    intro B mem
    cases mem with
    | head => exact hy
    | tail _ hb => exact persistence m v B hxy (h B hb)
  | applyImp _ _ i j => exact fun x h => i x h x (m.up x) (j x h)
  | leftK _ i => exact fun x h y hy => (i x h y hy).1
  | rightK _ i => exact fun x h y hy => (i x h y hy).2
  | fact _ i => exact fun x h => i x h x (f x)
  | liftRefutation _ i =>
    intro _ _ _ _ h
    obtain ⟨z, _, hz⟩ := h
    exact i z (fun _ e => nomatch e) z (m.up z) hz
  | eliminate h _ i => exact fun x hx => hd h _ x (i x hx)

theorem no_moore (p : Form) : Deriv dne laws [] (neg (know (conundrum p))) := by
  have h : Deriv dne laws [know (conundrum p)] (know (conundrum p)) :=
    .premise (.head _)
  exact .impIn (.applyImp (.fact (.rightK h)) (.leftK h))

theorem weak_step
    (inst : Deriv dne laws (neg (know A) :: A :: Γ) (canKnow (conundrum A))) :
    Deriv dne laws (A :: Γ) (neg (neg (know A))) :=
  .impIn (.applyImp (.liftRefutation (no_moore A))
    (.applyImp inst (.pair (.premise (.tail _ (.head _))) (.premise (.head _)))))

def noneGiven (_ : Form) : Prop := False
def allInstances (B : Form) : Prop := ∃ p, B = canKnow p

theorem constructive_proof (p : Form) :
    Deriv false noneGiven [canKnow (conundrum p)] (weak p) :=
  .impIn (weak_step (.premise (.tail _ (.tail _ (.head _)))))

theorem classical_proof (p : Form) :
    Deriv true noneGiven [canKnow (conundrum p)] (known p) :=
  .impIn (.eliminate rfl (weak_step (.premise (.tail _ (.tail _ (.head _))))))

theorem classical_scheme (p : Form) : Deriv true allInstances [] (known p) :=
  .impIn (.eliminate rfl (weak_step (.law ⟨conundrum p, rfl⟩)))

open MNN.Three MNN.Three.Node

/-- The mode without double-negation elimination cannot derive OP even
    with every instance of KP as a global law. -/
theorem no_constructive_collapse :
    ¬ Deriv false allInstances [] (known (letter 0)) := by
  intro proof
  have lawsOK : ∀ B, allInstances B → ∀ u, force sample (upset sample x) B u := by
    rintro _ ⟨p, rfl⟩
    exact all_kp _ p
  have actual := sound sample (upset sample x) ref_k (fun h => Bool.noConfusion h)
    lawsOK proof x (fun _ e => nomatch e)
  exact at_root.2.2.2.2.2 actual

end Deduction

/-! Part V. One-agent changes of information, following Holliday's link
    cutting. The future-free sublanguage here includes past modalities.
    A valuation of atoms is fixed throughout a hypothetical update. -/
namespace Time

abbrev History (W : Type) := Nat → Relation W
abbrev Values (W : Type) := Nat → Assertion W
inductive Past where
  | atom (n : Nat)
  | neg (A : Past)
  | conj (A B : Past)
  | know (A : Past)
  | yesterday (A : Past)
  | previously (A : Past)

def eval (v : Values W) (h : History W) : Past → Nat → Assertion W
  | .atom n => fun _ => v n
  | .neg A => fun t => deny (eval v h A t)
  | .conj A B => fun t => both (eval v h A t) (eval v h B t)
  | .know A => fun t => box (h t) (eval v h A t)
  | .yesterday A => fun t x => ∃ s, t = s+1 ∧ eval v h A s x
  | .previously A => fun t x => ∃ s, s < t ∧ eval v h A s x

def Agrees (h j : History W) (t : Nat) : Prop := ∀ s, s ≤ t → h s = j s

theorem unaltered (v : Values W) (h j : History W) (A : Past) (t : Nat)
    (same : Agrees h j t) (x : W) :
    eval v h A t x ↔ eval v j A t x := by
  induction A generalizing t x with
  | atom _ => exact Iff.rfl
  | neg _ i => exact not_congr (i t same x)
  | conj _ _ i k => exact and_congr (i t same x) (k t same x)
  | know A i =>
    have step := same t (Nat.le_refl t)
    change box (h t) (eval v h A t) x ↔ box (j t) (eval v j A t) x
    rw [step]
    exact ⟨fun hk y hy => (i t same y).mp (hk y hy),
      fun hk y hy => (i t same y).mpr (hk y hy)⟩
  | yesterday _ i =>
    constructor
    · rintro ⟨s, rfl, hs⟩
      exact ⟨s, rfl, (i s (fun u hu => same u (Nat.le.step hu)) x).mp hs⟩
    · rintro ⟨s, rfl, hs⟩
      exact ⟨s, rfl, (i s (fun u hu => same u (Nat.le.step hu)) x).mpr hs⟩
  | previously _ i =>
    constructor
    · rintro ⟨s, hl, hs⟩
      exact ⟨s, hl, (i s (fun u hu => same u (Nat.le_trans hu (Nat.le_of_lt hl))) x).mp hs⟩
    · rintro ⟨s, hl, hs⟩
      exact ⟨s, hl, (i s (fun u hu => same u (Nat.le_trans hu (Nat.le_of_lt hl))) x).mpr hs⟩

/-- Preserve exactly those old links whose ends agree about q. -/
def cut (e : Relation W) (q : Assertion W) : Relation W :=
  fun x y => e x y ∧ (q x ↔ q y)

theorem cut_equivalence (e : Relation W) (q : Assertion W) (he : Equivalence e) :
    Equivalence (cut e q) :=
  ⟨fun x => ⟨he.refl x, Iff.rfl⟩, fun h => ⟨he.symm h.1, h.2.symm⟩,
    fun h g => ⟨he.trans h.1 g.1, h.2.trans g.2⟩⟩

def after (h : History W) (t : Nat) (q : Assertion W) : History W :=
  fun s => if s ≤ t then h s else cut (h t) q

theorem same_past (h : History W) (t : Nat) (q : Assertion W) :
    Agrees h (after h t q) t := fun _ hle => (ite_eq_left hle).symm

theorem preserved (h : History W) (t : Nat) (q : Assertion W)
    (he : ∀ s, Equivalence (h s)) :
    ∀ s, Equivalence (after h t q s) := by
  intro s
  unfold after
  by_cases hle : s ≤ t
  · rw [ite_eq_left hle]
    exact he s
  · rw [ite_eq_right hle]
    exact cut_equivalence _ _ (he t)

/-- Single-update, past-language case of Holliday's Proposition 9.
    The link cut is checked against the hypothetical history itself.
    Tomorrow's knowledge concerns the time before the update. -/
theorem past_ascertainable (v : Values W) (h : History W)
    (he : ∀ s, Equivalence (h s)) (t : Nat) (A : Past) (x : W)
    (truth : eval v h A t x) :
    ∃ j : History W, Agrees h j t ∧ (∀ s, Equivalence (j s)) ∧
      eval v j A t x ∧
      (∀ y z, j (t+1) y z ↔ cut (j t) (eval v j A t) y z) ∧
      eval v j (.know (.yesterday A)) (t+1) x := by
  let q := eval v h A t
  let j := after h t q
  have same : Agrees h j t := same_past h t q
  have stable (y : W) : q y ↔ eval v j A t y := unaltered v h j A t same y
  have next : j (t+1) = cut (h t) q :=
    ite_eq_right (Nat.not_succ_le_self t)
  refine ⟨j, same, preserved h t q he, (stable x).mp truth, ?_, ?_⟩
  · intro y z
    rw [next]
    have ht := same t (Nat.le_refl t)
    exact ⟨fun hyz => ⟨ht ▸ hyz.1, (stable y).symm.trans (hyz.2.trans (stable z))⟩,
      fun hyz => ⟨ht.symm ▸ hyz.1, (stable y).trans (hyz.2.trans (stable z).symm)⟩⟩
  · intro y hy
    have hcut : cut (h t) q x y := next ▸ hy
    exact ⟨t, rfl, (stable y).mp (hcut.2.mp truth)⟩

/-- Re-evaluating 'unknown' after the announcement changes the claim. -/
theorem changed_content (e : Relation W) (p : Assertion W) (x : W)
    (ex : e x x) (hx : moore (box e) p x) :
    let j := cut e (moore (box e) p)
    box j (moore (box e) p) x ∧ ¬ moore (box j) p x ∧
    ¬ box j (moore (box j) p) x :=
  ⟨fun _ hy => hy.2.mp hx, fun h => h.2 (fun _ hy => (hy.2.mp hx).1),
    at_point (box_regular _ _ ⟨ex, Iff.rfl⟩) p⟩

def neverLater (h : History W) (p : Assertion W) (t : Nat) : Assertion W :=
  fun x => p x ∧ ∀ s, t < s → ¬ box (h s) p x

/-- Knowing p and its perpetual future unknownness at a later time
    contradicts the original claim, even outside the announcement model. -/
theorem future_blocked (h : History W) (p : Assertion W) (t s : Nat) (x : W)
    (later : t < s) (f : h s x x) : ¬ box (h s) (neverLater h p t) x :=
  fun hk => (hk x f).2 s later (fun y hxy => (hk y hxy).1)

theorem future_witness (t : Nat) :
    neverLater (fun _ => Tests.universal) Tests.yes t true :=
  ⟨rfl, fun _ _ hk => Bool.noConfusion (hk false True.intro)⟩

end Time
end Reconstruction

end Philosophy.Arguments.Knowability
end
