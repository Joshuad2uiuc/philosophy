module

public import Philosophy.Logic.Relational

/-!
# Knowledge, belief and public announcements

Rendsvig, Symons and Wang, SEP *Epistemic Logic* §§2.6, 3.2.
Baltag and Renne, SEP *Dynamic Epistemic Logic* §§2.1–2.3.

A proposition is a predicate on worlds. A changing information state
restricts which worlds remain available. We evaluate at surviving worlds.
The modalities quantify over exactly those alternatives still present.
The group consists of all agents in the given type.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Knowledge

abbrev Relation (W : Type) := W → W → Prop
abbrev Claim (W : Type) := W → Prop
abbrev Network (A W : Type) := A → Relation W

variable {W A : Type}

def box (r : Relation W) (p : Claim W) (x : W) := Relational.box r p x

/-- If all belief alternatives remain possible for knowledge (KB1),
belief has a witness (D) and the knowledge relation is Euclidean (5),
then believing oneself to know entails knowing. Compare Voorbraak's
result as reported in SEP §2.6. The proof uses the frame conditions. -/
theorem believes_knows {k b : Relation W}
    (included : ∀ x y, b x y → k x y) (serial : ∀ x, ∃ y, b x y)
    (euclidean : ∀ x y z, k x y → k x z → k y z)
    (p : Claim W) (x : W) (h : box b (box k p) x) : box k p x := by
  obtain ⟨y, hy⟩ := serial x
  exact fun z hz => h y hy z (euclidean x y z (included x y hy) hz)

/-- Adding KB3, that believers take themselves to know, collapses the
two attitudes. There is no need to assume that either entails truth. -/
theorem collapse {k b : Relation W}
    (included : ∀ x y, b x y → k x y) (serial : ∀ x, ∃ y, b x y)
    (euclidean : ∀ x y z, k x y → k x z → k y z)
    (conviction : ∀ p x, box b p x → box b (box k p) x)
    (p : Claim W) (x : W) : box k p x ↔ box b p x :=
  ⟨fun h y hy => h y (included x y hy),
   fun h => believes_knows included serial euclidean p x (conviction p x h)⟩

/-- A monitor always treats the light as on, while both readings
remain epistemically possible. All three frame conditions still hold. -/
theorem faulty_monitor :
    let k : Relation Bool := fun _ _ => True
    let b : Relation Bool := fun _ y => y = true
    let on : Claim Bool := fun y => y = true
    (∀ x y, b x y → k x y) ∧ (∀ x, ∃ y, b x y) ∧
    (∀ x y z, k x y → k x z → k y z) ∧
    (∀ p x, box k p x → p x) ∧
    box b on false ∧ ¬on false ∧ ¬box k on false ∧ ¬box b (box k on) false :=
  ⟨fun _ _ _ => trivial, fun _ => ⟨true,rfl⟩, fun _ _ _ _ _ => trivial,
   fun _ x h => h x trivial, fun _ h => h, Bool.false_ne_true,
   fun h => Bool.false_ne_true (h false trivial),
   fun h => Bool.false_ne_true (h true rfl false trivial)⟩

/-- Statements may depend on the current domain, for example ignorance. -/
abbrev Statement (W : Type) := Claim W → Claim W

def knows (r : Network A W) (a : A) (live p : Claim W) (x : W) :=
  ∀ y, live y → r a x y → p y

def distributed (r : Network A W) (live p : Claim W) (x : W) :=
  ∀ y, live y → (∀ a, r a x y) → p y

/-- Finite paths in the union of the agents' restricted relations.
A path of length zero is allowed at every surviving world. -/
inductive Reach (r : Network A W) (live : Claim W) (x : W) : W → Prop
  | start : live x → Reach r live x x
  | step {y z} : Reach r live x y → (a : A) → r a y z → live z → Reach r live x z

def common (r : Network A W) (live p : Claim W) (x : W) :=
  ∀ y, Reach r live x y → p y

/-- Evaluate the news in the old domain before restricting it. -/
def restrict (live : Claim W) (news : Statement W) : Claim W :=
  fun x => live x ∧ news live x

/-- A box for a truthful public announcement, used at live worlds.
A false precondition makes the implication vacuous. -/
def after (news post : Statement W) : Statement W :=
  fun live x => news live x → post (restrict live news) x

/-- Publicly announcing a fact independent of the domain makes it
common knowledge, including along paths of arbitrary finite length. -/
theorem public_fact (r : Network A W) (p live : Claim W) (x : W) :
    after (fun _ => p) (fun d => common r d p) live x := by
  intro _ y path
  cases path with
  | start h => exact h.2
  | step _ _ _ h => exact h.2

def moore (r : Network A W) (a : A) (p : Claim W) : Statement W :=
  fun d x => p x ∧ ¬knows r a d p x

/-- Announcing that p holds and a does not know p defeats the
ignorance conjunct. Only p has to be independent of the domain. -/
theorem moore_fails (r : Network A W) (a : A) (p live : Claim W) (x : W) :
    after (moore r a p) (fun d y => knows r a d p y ∧ ¬moore r a p d y) live x := by
  intro _
  have h : knows r a (restrict live (moore r a p)) p x := fun _ hy _ => hy.2.1
  exact ⟨h,fun old => old.2 h⟩

/-- A room without windows when it is raining. The antecedent really
can be true and the actual world survives. -/
theorem rain :
    let r : Network Unit Bool := fun _ _ _ => True
    let wet : Claim Bool := fun b => b = true
    let live : Claim Bool := fun _ => True
    let msg := moore r () wet
    msg live true ∧ restrict live msg true ∧ ¬msg (restrict live msg) true := by
  intro r wet live msg
  have h : msg live true := ⟨rfl, fun knowsWet => Bool.false_ne_true (knowsWet false trivial trivial)⟩
  exact ⟨h, ⟨trivial,h⟩, (moore_fails r () wet live true h).2⟩

/-! ## Two muddy children

Our two-child version of the puzzle discussed by van Ditmarsch and
Kooi, *The secret of my success*. Each sees just the other forehead.
A joint negative answer records the children's simultaneous responses.
-/
namespace Mud
abbrev Scene := Bool × Bool
def allScenes : Claim Scene := fun _ => True
def dirty (a : Bool) (x : Scene) := (if a then x.2 else x.1) = true
def sees : Network Bool Scene :=
  fun a x y => if a then x.1 = y.1 else x.2 = y.2
def eitherDirty (x : Scene) := x.1 = true ∨ x.2 = true
def both (x : Scene) := x.1 = true ∧ x.2 = true
def actual : Scene := (true,true)

theorem partitions (a : Bool) : Equivalence (sees a) := by
  cases a <;> exact ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

/-- The pair of observations locates the actual world, even though
neither child can tell that both are muddy. -/
theorem pooled :
    distributed sees allScenes both actual ∧
    ∀ a, ¬knows sees a allScenes both actual := by
  constructor
  · exact fun _ _ agree => ⟨Eq.symm (agree true), Eq.symm (agree false)⟩
  intro a k
  cases a
  · exact Bool.false_ne_true (k (false,true) trivial rfl).1
  · exact Bool.false_ne_true (k (true,false) trivial rfl).2

/-- Each sees mud. Alternating two agents' alternatives reaches the
clean pair. A parent's public statement removes that path. -/
theorem before_and_after :
    (∀ a, knows sees a allScenes eitherDirty actual) ∧
    ¬common sees allScenes eitherDirty actual ∧
    common sees (restrict allScenes (fun _ => eitherDirty)) eitherDirty actual := by
  refine ⟨?_,?_,public_fact sees eitherDirty allScenes actual (.inl rfl)⟩
  · intro a y _ agree
    cases a
    · exact .inr (Eq.symm agree)
    · exact .inl (Eq.symm agree)
  intro c
  have first : Reach sees allScenes actual (false,true) :=
    .step (.start trivial) false rfl trivial
  exact (c (false,false) (.step first true rfl trivial)).elim Bool.false_ne_true Bool.false_ne_true

def parent := restrict allScenes (fun _ => eitherDirty)
def silent : Statement Scene := fun d x => ∀ a,
  ¬knows sees a d (dirty a) x ∧ ¬knows sees a d (fun y => ¬dirty a y) x

/-- Without the parent's assertion neither child could step forward
in any state. With it, the simultaneous silence singles out the pair. -/
theorem silence (x : Scene) :
    silent allScenes x ∧ (restrict parent silent x ↔ both x) := by
  constructor
  · intro a
    cases a
    · exact ⟨fun h => Bool.false_ne_true (h (false,x.2) trivial rfl),
        fun h => h (true,x.2) trivial rfl rfl⟩
    · exact ⟨fun h => Bool.false_ne_true (h (x.1,false) trivial rfl),
        fun h => h (x.1,true) trivial rfl rfl⟩
  constructor
  · rintro ⟨_,quiet⟩
    constructor
    · cases e : x.1 with
      | true => rfl
      | false =>
        apply False.elim
        apply (quiet true).1
        intro y hy eq
        exact hy.2.resolve_left (fun k => Bool.false_ne_true (e.symm.trans (Eq.trans eq k)))
    · cases e : x.2 with
      | true => rfl
      | false =>
        apply False.elim
        apply (quiet false).1
        intro y hy eq
        exact hy.2.resolve_right (fun k => Bool.false_ne_true (e.symm.trans (Eq.trans eq k)))
  rintro ⟨l,r⟩
  refine ⟨⟨trivial,.inl l⟩,?_⟩
  intro a
  cases a
  · exact ⟨fun h => Bool.false_ne_true (h (false,x.2) ⟨trivial,.inr r⟩ rfl),
      fun h => h x ⟨trivial,.inl l⟩ rfl l⟩
  · exact ⟨fun h => Bool.false_ne_true (h (x.1,false) ⟨trivial,.inl l⟩ rfl),
      fun h => h x ⟨trivial,.inr r⟩ rfl r⟩

/-- Both children can answer after hearing that neither could answer
at the previous stage. Both public preconditions hold in this scene. -/
theorem second_round :
    parent actual ∧ silent parent actual ∧
    ∀ a, knows sees a (restrict parent silent) (dirty a) actual := by
  have live := (silence actual).2.mpr ⟨rfl,rfl⟩
  refine ⟨live.1,live.2,?_⟩
  intro a y hy _
  have b := (silence y).2.mp hy
  cases a
  · exact b.1
  · exact b.2

end Mud
end Philosophy.Logic.Studies.Knowledge
end
