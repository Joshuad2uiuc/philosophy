module

public import Init

/-!
# What a box can fail to preserve

The relational baseline is James Garson's SEP *Modal Logic*, §§2 and 6.
For a different reading of the box we follow Sonja Smets and Fernando
Velázquez-Quesada, SEP *Philosophical Aspects of Multi-Modal Logic* §2.5.
For a different treatment of accessible points we follow Francesco Berto
and Mark Jago, SEP *Impossible Worlds* §§5.1 and 5.3.

The two changes are independent. Evidence still respects implication
between truth sets. An open world can distinguish even formulas that
have the same truth value in every ordinary world.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.ModalAlternatives

namespace Evidence

abbrev Claim (W : Type) := W → Prop
abbrev Family (W : Type) := Claim W → Prop
variable {W : Type}

/-- One agent with the same basic evidence at every point. Each
report allows at least one possibility. Total ignorance is included. -/
structure Base (W : Type) where
  has : Family W
  total : has (fun _ => True)
  possible : ∀ u, has u → ∃ x, u x

def box (e : Base W) (p : Claim W) :=
  ∃ u, e.has u ∧ ∀ x, u x → p x

theorem monotone {e : Base W} {p q : Claim W} (h : ∀ x, p x → q x)
    (a : box e p) : box e q := by
  obtain ⟨u, hu, k⟩ := a
  exact ⟨u,hu,fun x hx => h x (k x hx)⟩

theorem valid_supported (e : Base W) {p : Claim W} (h : ∀ x, p x) : box e p :=
  ⟨_,e.total,fun x _ => h x⟩

def Refines (e : Base W) :=
  ∀ u v, e.has u → e.has v → ∃ z, e.has z ∧ ∀ x, z x → u x ∧ v x

def Distribution (e : Base W) :=
  ∀ p q : Claim W, box e (fun x => p x → q x) → box e p → box e q

/-- Exactly when do two separate reports support a modus ponens step?
They need a common refinement among the available reports. The exact
intersection need not itself be a report. -/
theorem distribution_iff (e : Base W) : Distribution e ↔ Refines e := by
  constructor
  · intro k u v hu hv
    exact k u (fun x => u x ∧ v x)
      ⟨v,hv,fun _ vx ux => ⟨ux,vx⟩⟩ ⟨u,hu,fun _ h => h⟩
  · rintro h p q ⟨u, hu, k⟩ ⟨v, hv, l⟩
    obtain ⟨z, hz, m⟩ := h u v hu hv
    exact ⟨z,hz,fun x hx => k x (m x hx).1 (l x (m x hx).2)⟩

/-- A combination of reports is consistent if it has a common point. -/
def together (f : Family W) (x : W) := ∀ u, f u → u x

def Maximal (e : Base W) (f : Family W) :=
  (∀ u, f u → e.has u) ∧ (∃ x, together f x) ∧
  ∀ g : Family W, (∀ u, f u → g u) → (∀ u, g u → e.has u) →
    (∃ x, together g x) → ∀ u, g u → f u

def believes (e : Base W) (p : Claim W) :=
  ∀ f, Maximal e f → ∀ x, together f x → p x

/-- Jointly compatible reports give a unique maximal collection, up to
membership. Its belief test uses the intersection of all the reports. -/
theorem joint_iff (e : Base W) (live : ∃ x, together e.has x) (p : Claim W) :
    believes e p ↔ ∀ x, together e.has x → p x := by
  have top : Maximal e e.has := ⟨fun _ h => h,live,fun _ _ h _ => h⟩
  constructor
  · exact fun b => b _ top
  · intro b f mf x hx
    have all := mf.2.2 e.has mf.1 (fun _ h => h) live
    exact b x (fun u hu => hx u (all u hu))

/-- A detector reports smoke. A second source excludes smoke without
fire. Each report leaves a different way for there to be no fire. -/
inductive Scene where
  | fog
  | blaze
  | clear
open Scene

def smoke : Claim Scene := fun x => x ≠ clear
def fire : Claim Scene := fun x => x = blaze
def reliable : Claim Scene := fun x => smoke x → fire x

def alarms : Base Scene where
  has u := u = (fun _ => True) ∨ u = smoke ∨ u = reliable
  total := .inl rfl
  possible := by
    rintro _ (rfl | rfl | rfl)
    · exact ⟨blaze,trivial⟩
    · exact ⟨blaze,fun h => Scene.noConfusion h⟩
    · exact ⟨blaze,fun _ => rfl⟩

/-- Even compatible evidence can defeat distribution. Combining reports
before drawing conclusions gives a different verdict. -/
theorem alarm :
    (∃ x, together alarms.has x) ∧ box alarms smoke ∧ box alarms reliable ∧
    ¬box alarms fire ∧ ¬Distribution alarms ∧ believes alarms fire := by
  have live : ∃ x, together alarms.has x := by
    refine ⟨blaze,?_⟩
    rintro _ (rfl | rfl | rfl)
    · trivial
    · exact fun h => Scene.noConfusion h
    · exact fun _ => rfl
  have sm : box alarms smoke := ⟨_,.inr (.inl rfl),fun _ h => h⟩
  have rel : box alarms reliable := ⟨_,.inr (.inr rfl),fun _ h => h⟩
  have lack : ¬box alarms fire := by
    rintro ⟨u, hu, cover⟩
    rcases hu with rfl | rfl | rfl
    · exact Scene.noConfusion (cover clear trivial)
    · exact Scene.noConfusion (cover fog (fun h => Scene.noConfusion h))
    · exact Scene.noConfusion (cover clear (fun h => (h rfl).elim))
  refine ⟨live,sm,rel,lack,fun k => lack (k smoke fire rel sm),(joint_iff _ live _).mpr ?_⟩
  exact fun _ all => all reliable (.inr (.inr rfl)) (all smoke (.inr (.inl rfl)))

/-- Two observers disagree about a switch. Each position has an
individual report. Neither position survives both maximal collections. -/
def switchReports : Base Bool where
  has u := ∃ x, u x
  total := ⟨true,trivial⟩
  possible := fun _ h => h

theorem switch_maximal (b : Bool) : Maximal switchReports (fun u => u b) := by
  refine ⟨fun _ h => ⟨b,h⟩,⟨b,fun _ h => h⟩,?_⟩
  rintro g extendsBase _ ⟨x,h⟩
  have e : x = b := h (· = b) (extendsBase _ rfl)
  exact e ▸ h

theorem disagreement (b : Bool) :
    box switchReports (· = b) ∧ ¬believes switchReports (· = b) := by
  refine ⟨⟨(· = b),⟨b,rfl⟩,fun _ h => h⟩,?_⟩
  intro h
  have e : (!b) = b := h _ (switch_maximal (!b)) (!b) (fun _ k => k)
  cases b <;> contradiction

end Evidence

namespace Worlds

/-- A box can express necessity or the agent's knowledge according to
the intended application. The open points can distinguish syntax. -/
inductive Formula where
  | atom (n : Nat)
  | imp (p q : Formula)
  | conj (p q : Formula)
  | box (p : Formula)

inductive Kind where
  | ordinary
  | blind
  | unrestricted
open Formula Kind

structure Model (W : Type) where
  kind : W → Kind
  sees : W → W → Prop
  value : W → Nat → Prop
  record : W → Formula → Prop

variable {W : Type}

/-- The ordinary and blind points agree about the propositional rules.
An unrestricted point consults the record for the whole formula. -/
def localValue (m : Model W) (x : W) (p : Formula) (regular : Prop) : Prop :=
  match m.kind x with
  | unrestricted => m.record x p
  | ordinary => regular
  | blind => regular

def holds (m : Model W) : Formula → W → Prop
  | atom n, x => localValue m x (atom n) (m.value x n)
  | imp p q, x => localValue m x (imp p q) (holds m p x → holds m q x)
  | conj p q, x => localValue m x (conj p q) (holds m p x ∧ holds m q x)
  | box p, x =>
    match m.kind x with
    | ordinary => ∀ y, m.sees x y → holds m p y
    | blind => False
    | unrestricted => m.record x (box p)

def valid (m : Model W) (p : Formula) :=
  ∀ x, m.kind x = ordinary → holds m p x

theorem box_iff {m : Model W} {x : W} (hx : m.kind x = ordinary) (p : Formula) :
    holds m (box p) x ↔ ∀ y, m.sees x y → holds m p y := by
  simp only [holds,hx]

/-- Consider Kripke's non-normal points where all boxes fail but the
propositional connectives still have their ordinary interpretation. -/
def NoOpen (m : Model W) := ∀ x, m.kind x ≠ unrestricted

theorem identity_everywhere {m : Model W} (h : NoOpen m) (p : Formula) (x : W) :
    holds m (imp p p) x := by
  cases e : m.kind x with
  | unrestricted => exact (h x e).elim
  | ordinary | blind => simp [holds,localValue,e]

theorem boxed_identity {m : Model W} (h : NoOpen m) (p : Formula) :
    valid m (box (imp p p)) :=
  fun _ hx => (box_iff hx _).mpr (fun y _ => identity_everywhere h p y)

/-- In this class, preservation of validity by necessitation in a
fixed model is equivalent to ordinary points seeing only ordinary
points. The converse uses just the boxed propositional identity. -/
theorem necessitation_iff {m : Model W} (h : NoOpen m) :
    (∀ p, valid m p → valid m (box p)) ↔
      ∀ x y, m.kind x = ordinary → m.sees x y → m.kind y = ordinary := by
  constructor
  · intro rule x y hx edge
    have twice := rule _ (boxed_identity h (atom 0))
    have once := (box_iff hx _).mp (twice x hx) y edge
    cases e : m.kind y with
    | ordinary => rfl
    | unrestricted => exact (h y e).elim
    | blind => simp [holds,e] at once
  exact fun closed p hp x hx =>
    (box_iff hx p).mpr (fun y edge => hp y (closed x y hx edge))

/-- Compare one ordinary point with a second point of the chosen
kind. All points see both. At the unrestricted point in this example
only the conjunction is recorded. -/
def pair (k : Kind) : Model Bool where
  kind x := if x then k else ordinary
  sees _ _ := True
  value _ _ := True
  record _ p := p = conj (atom 0) (atom 1)

/-- The first box of a propositional identity is valid for every
model in this class. The second box already fails in the pair. -/
theorem one_box_only (p : Formula) :
    NoOpen (pair blind) ∧ valid (pair blind) (box (imp p p)) ∧
    ¬holds (pair blind) (box (box (imp p p))) false := by
  have h : NoOpen (pair blind) := by
    intro x
    cases x <;> simp [pair]
  refine ⟨h,boxed_identity h p,?_⟩
  intro twice
  exact (box_iff (m := pair blind) (x := false) rfl _).mp twice true trivial

/-- A weaker constraint on open records suffices for conjunction
elimination under the box, even if they omit unrelated consequences. -/
def Projects (m : Model W) :=
  ∀ y, m.kind y = unrestricted →
    ∀ p q, m.record y (conj p q) → m.record y p

theorem project {m : Model W} (h : Projects m) (p q : Formula) :
    valid m (imp (box (conj p q)) (box p)) := by
  intro x hx
  rw [holds,localValue,hx]
  intro k
  apply (box_iff hx _).mpr
  intro y edge
  have both := (box_iff hx _).mp k y edge
  cases e : m.kind y with
  | ordinary | blind =>
    simp only [holds,localValue,e] at both
    exact both.1
  | unrestricted =>
    simp only [holds,localValue,e] at both
    have get := h y e p q both
    cases p <;> simp only [holds,localValue,e] <;> exact get

/-- A normal observer sees the actual world and an open record.
The conjunction entails its first part at every ordinary point,
yet the observer has the conjunction without that part. Keeping
the same frame and making both points ordinary restores projection. -/
theorem missing_part :
    let p := atom 0
    let q := atom 1
    let m := pair unrestricted
    valid m (imp (conj p q) p) ∧ holds m (box (conj p q)) false ∧
      ¬holds m (box p) false ∧
      valid (pair ordinary) (imp (box (conj p q)) (box p)) := by
  intro p q m
  refine ⟨?_,?_,?_,project ?_ _ _⟩
  · intro x hx
    simp only [holds,localValue,hx]
    exact And.left
  · apply (box_iff (m := m) (x := false) rfl _).mpr
    intro y _
    cases y
    · exact ⟨trivial,trivial⟩
    · exact rfl
  · intro k
    have miss := (box_iff (m := m) (x := false) rfl p).mp k true trivial
    exact Formula.noConfusion (show atom 0 = conj (atom 0) (atom 1) from miss)
  · intro x hx
    cases x <;> contradiction

/-- Repair only the record. It now also contains the first part of
its sole conjunction, but it still omits even p → p. -/
def partialRecord : Model Bool :=
  {pair unrestricted with
    record := fun _ f => f = conj (atom 0) (atom 1) ∨ f = atom 0}

theorem limited_closure :
    (∀ p q, valid partialRecord (imp (box (conj p q)) (box p))) ∧
    holds partialRecord (box (conj (atom 0) (atom 1))) false ∧
    holds partialRecord (box (atom 0)) false ∧
    valid partialRecord (imp (atom 0) (atom 0)) ∧
    ¬holds partialRecord (box (imp (atom 0) (atom 0))) false := by
  have h : Projects partialRecord := by
    intro y _ p q recd
    rcases recd with e | e
    · exact .inr (Formula.conj.inj e).1
    · contradiction
  have known : holds partialRecord (box (conj (atom 0) (atom 1))) false := by
    apply (box_iff (m := partialRecord) (x := false) rfl _).mpr
    intro y _
    cases y
    · exact ⟨trivial,trivial⟩
    · exact .inl rfl
  have k : holds partialRecord (box (atom 0)) false :=
    (show holds partialRecord (box (conj (atom 0) (atom 1))) false →
       holds partialRecord (box (atom 0)) false from
       project h (atom 0) (atom 1) false rfl) known
  refine ⟨project h,known,k,?_,?_⟩
  · intro x hx
    simp [holds,localValue,hx]
  · intro b
    have miss := (box_iff (m := partialRecord) (x := false) rfl _).mp b true trivial
    change partialRecord.record true (imp (atom 0) (atom 0)) at miss
    rcases miss with e | e <;> contradiction

end Worlds
end Philosophy.Logic.Studies.ModalAlternatives
end
