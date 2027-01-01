module

public import Init

/-!
# Individual concepts and mass predication

The two studies ask when a denotation permits replacement. The first uses
total individual concepts and the possibility clauses in Fitting's account
of FOIL. The second tests the single-sum treatment of mass predicates
discussed by David Nicolas. Neither requires an object language parser.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Intensions

universe u v

namespace Concept

variable {W : Type u} {D : Type v}

/-- Freeze the current bearer of a description before taking possibility. -/
def DeRe (R : W → W → Prop) (w : W) (f : W → D) (P : W → D → Prop) : Prop :=
  ∃ z, R w z ∧ P z (f w)

/-- Resolve the description at the witness world. -/
def DeDicto (R : W → W → Prop) (w : W) (f : W → D) (P : W → D → Prop) : Prop :=
  ∃ z, R w z ∧ P z (f z)

def RigidAt (R : W → W → Prop) (w : W) (f : W → D) : Prop :=
  ∀ z, R w z → f z = f w

/-- Local rigidity suffices for Fitting's scope equivalence. Its converse
here quantifies over all semantic tests, including one that isolates a world. -/
theorem scope_iff_rigid (R : W → W → Prop) (w : W) (f : W → D) :
    (∀ P, DeRe R w f P ↔ DeDicto R w f P) ↔ RigidAt R w f := by
  constructor
  · intro h z hz
    obtain ⟨i, _, rfl, hi⟩ :=
      (h (fun i x => z = i ∧ x = f w)).mp ⟨z, hz, rfl, rfl⟩
    exact hi
  · intro h P
    constructor
    · rintro ⟨i, hi, t⟩
      exact ⟨i, hi, by rw [h i hi]; exact t⟩
    · rintro ⟨i, hi, t⟩
      exact ⟨i, hi, by rw [← h i hi]; exact t⟩

/-- Today and tomorrow are coded by false and true. The chair changes.
Only tomorrow is at issue. A description of today's holder as an individual
is rigid. The office itself has a different holder tomorrow. -/
def tomorrow (_ z : Bool) : Prop := z = true

theorem rotating_chair :
    (id false = (fun _ : Bool => false) false) ∧
    DeRe tomorrow false id (fun _ x => x = false) ∧
    ¬DeDicto tomorrow false id (fun _ x => x = false) ∧
    DeDicto tomorrow false (fun _ => false) (fun _ x => x = false) ∧
    DeDicto tomorrow false id (fun _ x => x = true) ∧
    ¬DeRe tomorrow false id (fun _ x => x = true) := by
  refine ⟨rfl, ⟨true, rfl, rfl⟩, ?_, ⟨true, rfl, rfl⟩, ⟨true, rfl, rfl⟩, ?_⟩
  · rintro ⟨z, hz, t⟩
    exact Bool.false_ne_true (t.symm.trans hz)
  · rintro ⟨_, _, t⟩
    exact Bool.false_ne_true t

/-- Fitting's coverage condition for object quantification, with an exact
converse for all predicates. The available concepts can be restricted. -/
theorem quantification_iff_coverage (available : (W → D) → Prop) (w : W) :
    (∀ P : D → Prop, (∀ x, P x) ↔ ∀ f, available f → P (f w)) ↔
    ∀ x, ∃ f, available f ∧ f w = x := by
  constructor
  · intro h
    exact (h (fun x => ∃ f, available f ∧ f w = x)).mpr (fun f a => ⟨f, a, rfl⟩)
  · intro cover P
    refine ⟨fun h f _ => h (f w), ?_⟩
    intro h x
    obtain ⟨f, a, rfl⟩ := cover x
    exact h f a

/-- Every person can be named at each time. No constant name picks the
chair at every time. Thus coverage alone gives no single choice concept. -/
theorem coverage_without_choice :
    (∀ w x : Bool, ∃ f : Bool → Bool, (∀ i j, f i = f j) ∧ f w = x) ∧
    ¬∃ f : Bool → Bool, (∀ i j, f i = f j) ∧ ∀ w, f w = w := by
  refine ⟨fun _ x => ⟨fun _ => x, fun _ _ => rfl, rfl⟩, ?_⟩
  rintro ⟨f, h, k⟩
  exact Bool.false_ne_true ((k false).symm.trans ((h false true).trans (k true)))

end Concept

namespace Mass

/-- Portions are nonempty collections of material units. -/
structure Portion (α : Type u) where
  has : α → Prop
  inhabited : ∃ i, has i

variable {α : Type u}

def Part (p q : Portion α) : Prop := ∀ i, p.has i → q.has i

def sum (p q : Portion α) : Portion α where
  has i := p.has i ∨ q.has i
  inhabited := p.inhabited.elim fun i h => ⟨i, .inl h⟩

def Cumulative (M : Portion α → Prop) : Prop :=
  ∀ p q, M p → M q → M (sum p q)

def Distributive (M : Portion α → Prop) : Prop :=
  ∀ p q, M p → Part q p → M q

/-- The extension of M consists of all the nonempty parts of one sum. -/
def Representable (M : Portion α → Prop) : Prop :=
  ∃ t, ∀ p, M p ↔ Part p t

/-- A finite, nonempty sum built from portions satisfying the noun. -/
inductive Built (M : Portion α → Prop) : Portion α → Prop
  | single (p) : M p → Built M p
  | join {p q} : Built M p → Built M q → Built M (sum p q)

def FiniteCover (M : Portion α → Prop) : Prop :=
  ∃ t, Built M t ∧ ∀ p, M p → Part p t

theorem built_holds {M : Portion α → Prop} (h : Cumulative M)
    {t : Portion α} (b : Built M t) : M t := by
  induction b with
  | single _ hp => exact hp
  | join _ _ hp hq => exact h _ _ hp hq

/-- The coverage hypothesis specifies how much aggregation is available.
Each closure condition is independently meaningful. -/
theorem representation_iff (M : Portion α → Prop) :
    Representable M ↔ Cumulative M ∧ Distributive M ∧ FiniteCover M := by
  constructor
  · rintro ⟨t, h⟩
    refine ⟨?_, ?_, t, .single t ((h t).mpr fun _ a => a), fun p => (h p).mp⟩
    · intro p q hp hq
      exact (h _).mpr fun i v => v.elim ((h p).mp hp i) ((h q).mp hq i)
    · intro p q hp sub
      exact (h q).mpr fun i x => (h p).mp hp i (sub i x)
  · rintro ⟨c, d, t, b, cover⟩
    exact ⟨t, fun p => ⟨cover p, d t p (built_holds c b)⟩⟩

/-- Each of two tables has two wooden components in this simplified inventory.
A furniture portion must contain both components of every table it touches. -/
abbrev Timber := Portion (Bool × Bool)

def wood (_ : Timber) : Prop := True

def furniture (p : Timber) : Prop :=
  ∀ i j k, p.has (i, j) → p.has (i, k)

def stock : Timber := ⟨fun _ => True, (false, false), trivial⟩

def loosePart : Timber := ⟨fun x => x = (false, false), _, rfl⟩

/-- Both nouns apply to the full stock and are cumulative. Only wood
is determined by the stock alone. -/
theorem same_stock :
    wood stock ∧ furniture stock ∧ Cumulative wood ∧ Cumulative furniture ∧
    wood loosePart ∧ ¬furniture loosePart ∧ Representable wood ∧
    ¬Representable furniture := by
  have allPieces : furniture stock := fun _ _ _ _ => trivial
  have missing : ¬furniture loosePart := by
    intro h
    exact Bool.false_ne_true (congrArg Prod.snd (h false false true rfl).symm)
  refine ⟨trivial, allPieces, fun _ _ _ _ => trivial, ?_, trivial, missing,
    ⟨stock, fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩, ?_⟩
  · intro p q hp hq i j k h
    exact h.imp (hp i j k) (hq i j k)
  · intro h
    exact missing (((representation_iff furniture).mp h).2.1 stock loosePart
      allPieces (fun _ _ => trivial))

/-- A portion must fit below some finite index. The bound can vary. -/
def bounded (p : Portion Nat) : Prop := ∃ n, ∀ i, p.has i → i ≤ n

def unit (i : Nat) : Portion Nat := ⟨fun j => j = i, i, rfl⟩

/-- Closure under binary sums gives no guarantee about infinite aggregation. -/
theorem bounded_without_total :
    Cumulative bounded ∧ Distributive bounded ∧
    (∀ i, bounded (unit i)) ∧ ¬Representable bounded := by
  have each : ∀ i, bounded (unit i) := fun i => ⟨i, fun _ h => Nat.le_of_eq h⟩
  refine ⟨?_, ?_, each, ?_⟩
  · rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨max a b, fun i hi => ?_⟩
    exact hi.elim (fun h => Nat.le_trans (ha i h) (Nat.le_max_left a b))
      (fun h => Nat.le_trans (hb i h) (Nat.le_max_right a b))
  · rintro p q ⟨a, ha⟩ sub
    exact ⟨a, fun i h => ha i (sub i h)⟩
  · rintro ⟨t, h⟩
    obtain ⟨n, hn⟩ := (h t).mpr (fun _ a => a)
    exact Nat.not_succ_le_self n (hn (n+1) ((h _).mp (each (n+1)) (n+1) rfl))

end Mass
end Philosophy.Logic.Studies.Intensions
end
