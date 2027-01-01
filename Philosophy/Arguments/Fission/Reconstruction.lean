module

public import Std
import Philosophy.Logic.Paths

/-!
# Parfit — Personal identity and fission

If either half of a divided brain would preserve what matters in survival, does transplanting
both preserve it for both recipients?
-/

@[expose] public section
namespace Philosophy.Arguments.Fission

namespace Reconstruction

/- Distinct stages within a slice must be occupied by distinct persons.
   Across slices a pair is linked exactly when its occupants are equal. -/
variable {A B T : Type}

def OneToOne {P : Type} (f : A → P) : Prop := ∀ a b, f a = f b → a = b

def IdentityReading (R : A → B → Prop) : Prop :=
  ∃ (Person : Type) (before : A → Person) (after : B → Person),
    OneToOne before ∧ OneToOne after ∧ ∀ x y, R x y ↔ before x = after y

def NoFission (R : A → B → Prop) : Prop := ∀ x y z, R x y → R x z → y = z
def NoFusion (R : A → B → Prop) : Prop := ∀ x y z, R x z → R y z → x = y

/-- Label each later stage with its unique predecessor if present.
    A genuinely new occupant receives a fresh label. -/
theorem identity_iff (R : A → B → Prop) :
    IdentityReading R ↔ NoFission R ∧ NoFusion R := by
  classical
  constructor
  · rintro ⟨P, f, g, fi, gi, same⟩
    exact ⟨fun x y z hy hz => gi y z (((same x y).mp hy).symm.trans ((same x z).mp hz)),
      fun x y z hx hy => fi x y (((same x z).mp hx).trans ((same y z).mp hy).symm)⟩
  · rintro ⟨unique, source⟩
    let later (b : B) : Sum A B :=
      if h : ∃ a, R a b then Sum.inl h.choose else Sum.inr b
    have transfer (a b) : R a b ↔ Sum.inl a = later b := by
      unfold later
      split
      · rename_i some
        exact ⟨fun edge => congrArg Sum.inl (source a _ b edge some.choose_spec),
          fun eq => (Sum.inl.inj eq).symm ▸ some.choose_spec⟩
      · rename_i none
        exact ⟨fun edge => False.elim (none ⟨_, edge⟩), fun eq => by cases eq⟩
    refine ⟨Sum A B, Sum.inl, later, fun _ _ eq => Sum.inl.inj eq, ?_, transfer⟩
    intro y z eq
    by_cases some : ∃ a, R a y
    · obtain ⟨a, edge⟩ := some
      exact unique a y z edge ((transfer a z).mpr (((transfer a y).mp edge).trans eq))
    · unfold later at eq
      rw [dite_eq_right some] at eq
      split at eq
      · cases eq
      · exact Sum.inr.inj eq

/-- One possible repair keeps precisely the links with no competitor
    at either endpoint. It does not select arbitrarily at a fork. -/
def isolated (R : A → B → Prop) (x : A) (y : B) :=
  R x y ∧ (∀ z, R x z → z = y) ∧ (∀ z, R z y → z = x)

theorem restrictive_reading (R : A → B → Prop) : IdentityReading (isolated R) :=
  (identity_iff _).mpr ⟨fun _ _ _ a b => b.2.1 _ a.1,
    fun _ _ _ a b => b.2.2 _ a.1⟩

theorem no_cost_iff (R : A → B → Prop) :
    (∀ x y, R x y → isolated R x y) ↔ IdentityReading R := by
  rw [identity_iff]
  exact ⟨fun all => ⟨fun x _ z left right => (all x z right).2.1 _ left,
    fun _ y z left right => (all y z right).2.2 _ left⟩,
    fun ⟨one, other⟩ x y h => ⟨h, fun z hz => one x z y hz h,
      fun z hz => other z x y hz h⟩⟩

/- A rival interpretation allows many people to share a stage. Each
   complete track still has one endpoint in each time slice. -/
def TrackReading (R : A → B → Prop) : Prop :=
  ∃ (Person : Type) (start : Person → A) (finish : Person → B),
    ∀ x y, R x y ↔ ∃ p, start p = x ∧ finish p = y

theorem tracks (R : A → B → Prop) : TrackReading R := by
  let P := {p : A × B // R p.1 p.2}
  refine ⟨P, fun p => p.val.1, fun p => p.val.2, fun x y => ?_⟩
  exact ⟨fun edge => ⟨⟨(x,y), edge⟩, rfl, rfl⟩, by
    rintro ⟨⟨⟨a,b⟩, yes⟩, rfl, rfl⟩
    exact yes⟩

theorem shared_stage_required {P : Type} {R : A → B → Prop}
    (start : P → A) (finish : P → B)
    (rep : ∀ x y, R x y ↔ ∃ p, start p = x ∧ finish p = y)
    {x y z} (left : R x y) (right : R x z) (two : y ≠ z) :
    ∃ p q, p ≠ q ∧ start p = start q ∧ finish p ≠ finish q := by
  obtain ⟨p, begP, endP⟩ := (rep x y).mp left
  obtain ⟨q, begQ, endQ⟩ := (rep x z).mp right
  have apart : finish p ≠ finish q := fun eq => two (endP.symm.trans (eq.trans endQ))
  exact ⟨p, q, fun eq => apart (congrArg finish eq), begP.trans begQ.symm, apart⟩

/- Compare surgeries preserving different sets of branches. -/
abbrev Concern (B : Type) := (B → Prop) → B → Prop
def singleton (b : B) : B → Prop := fun c => c = b

def OneSuccess (care : Concern B) := ∀ b, care (singleton b) b

/-- This is the crucial *branchwise* value premise. -/
def PreservesEach (care : Concern B) :=
  ∀ (s t : B → Prop), (∀ b, s b → t b) → ∀ b, care s b → care t b

def PreservesSome (care : Concern B) :=
  ∀ (s t : B → Prop), (∀ b, s b → t b) → (∃ b, care s b) → ∃ b, care t b

def SurvivesAs (care : Concern B) (s : B → Prop) (_ : Unit) (b : B) := care s b

theorem double_success (care : Concern B) (single : OneSuccess care)
    (more : PreservesEach care) (s : B → Prop) {l r : B}
    (left : s l) (right : s r) (separate : l ≠ r) :
    care s l ∧ care s r ∧ ¬ IdentityReading (SurvivesAs care s) := by
  have important (b) (inSet : s b) : care s b :=
    more (singleton b) s (fun c h => (show c = b from h).symm ▸ inSet) b (single b)
  have yes := important l left
  have also := important r right
  exact ⟨yes, also, fun idR => separate (((identity_iff _).mp idR).1 () l r yes also)⟩

def regard : Concern B := fun s b => s b
def lone : Concern B := fun s b => s b ∧ ∀ c, s c → c = b

theorem direct_concern :
    OneSuccess (regard (B := B)) ∧ PreservesEach (regard (B := B)) :=
  ⟨fun _ => rfl, fun _ _ subset _ h => subset _ h⟩

def both : Bool → Prop := fun _ => True

theorem lone_cost :
    OneSuccess (lone (B := Bool)) ∧ (∀ s : Bool → Prop, IdentityReading (SurvivesAs lone s)) ∧
    ¬ (∃ b, lone both b) ∧ ¬ PreservesSome (lone (B := Bool)) := by
  have yes : OneSuccess (lone (B := Bool)) :=
    fun _ => ⟨rfl, fun _ h => h⟩
  have no : ¬ ∃ b, lone both b := by
    rintro ⟨b, _, one⟩
    exact Bool.noConfusion ((one true True.intro).trans (one false True.intro).symm)
  refine ⟨yes, fun s => (identity_iff _).mpr ⟨?_, fun _ _ _ _ _ => rfl⟩, no,
    fun persists => no (persists (singleton true) both (fun _ _ => True.intro) ⟨true, yes true⟩)⟩
  exact fun _ _ _ a b => b.2 _ a.1

/-- Preserving the existence of *some* beneficiary does not require
    preserving the original beneficiary. A privileged side demonstrates it. -/
def privileged : Concern Bool :=
  fun s b => s b ∧ (s true → b = true)

theorem weak_survival :
    OneSuccess privileged ∧ PreservesSome privileged ∧ ¬ PreservesEach privileged ∧
    (∀ s, IdentityReading (SurvivesAs privileged s)) ∧
    privileged both true ∧ ¬ privileged both false := by
  have yes : OneSuccess privileged := fun _ => ⟨rfl, fun h => Eq.symm h⟩
  have no : ¬ privileged both false := fun h => Bool.noConfusion (h.2 True.intro)
  refine ⟨yes, ?_, ?_, ?_, ⟨True.intro, fun _ => rfl⟩, no⟩
  · rintro s t subset ⟨b, good, _⟩
    by_cases h : t true
    · exact ⟨true, h, fun _ => rfl⟩
    · exact ⟨b, subset b good, fun f => False.elim (h f)⟩
  · exact fun more => no (more (singleton false) both (fun _ _ => True.intro) _ (yes false))
  · intro s
    apply (identity_iff _).mpr
    refine ⟨?_, fun _ _ _ _ _ => rfl⟩
    intro x y z a b
    by_cases yesTrue : s true
    · exact (a.2 yesTrue).trans (b.2 yesTrue).symm
    · cases y <;> cases z
      · rfl
      · exact False.elim (yesTrue b.1)
      · exact False.elim (yesTrue a.1)
      · rfl

/-- Symmetry in a double transplant supplies a different route to
    the incompatibility, even with the weaker existential premise. -/
theorem fair_survival (care : Concern Bool) (single : OneSuccess care)
    (more : PreservesSome care) (fair : care both true ↔ care both false) :
    ¬ IdentityReading (SurvivesAs care both) := by
  obtain ⟨b, yes⟩ := more (singleton true) both (fun _ _ => True.intro) ⟨true, single true⟩
  have first : care both true := by
    cases b
    · exact fair.mpr yes
    · exact yes
  intro idR
  exact Bool.noConfusion (((identity_iff _).mp idR).1 () true false first (fair.mp first))

/- Build a psychological relation independently of an identity assignment.
   A link transmits an actual trace under the specified causal history.
   Repeated links give directed continuity. -/
structure Life (T : Type) where
  age : T → Nat
  channel : T → T → Prop
  record : T → Nat → Prop

def Direct (g : Life T) (x y : T) :=
  g.age x < g.age y ∧ g.channel x y ∧ ∃ i, g.record x i ∧ g.record y i

inductive Continuous (g : Life T) : T → T → Prop where
  | step {x y} : Direct g x y → Continuous g x y
  | add {x y z} : Continuous g x y → Direct g y z → Continuous g x z

theorem transitive {g : Life T} {x y z : T}
    (a : Continuous g x y) (b : Continuous g y z) : Continuous g x z := by
  have path {u v} : Continuous g u v ↔ Relation.TransGen (Direct g) u v :=
    Logic.Paths.nonempty Continuous.rec
  exact path.mpr ((path.mp a).trans (path.mp b))

theorem directed {g : Life T} {x y : T} (h : Continuous g x y) : g.age x < g.age y := by
  induction h with
  | step d => exact d.1
  | add _ d ih => exact Nat.lt_trans ih d.1

inductive Stage where
  | original
  | child (branch : Bool)
  | later (branch : Bool)
  | imitation

open Stage

def transplant : Life Stage where
  age
    | .original => 0
    | .child _ | .imitation => 1
    | .later _ => 2
  channel
    | .original, .child _ => True
    | .child a, .later b => a = b
    | _, _ => False
  record
    | .original => fun i => i = 0
    | .child _ | .imitation => fun i => i = 0 ∨ i = 1
    | .later _ => fun i => i = 1

def heirs (_ : Unit) (b : Bool) := Continuous transplant original (child b)

theorem first_link (b : Bool) : Direct transplant original (child b) :=
  ⟨(by decide : 0 < 1), True.intro, 0, rfl, .inl rfl⟩

theorem operation :
    (∀ b, heirs () b) ∧ ¬ IdentityReading heirs ∧ TrackReading heirs ∧
    ¬ Continuous transplant (child true) (child false) := by
  have every (b) : heirs () b := .step (first_link b)
  refine ⟨every, fun idR => ?_, tracks _, fun path => ?_⟩
  · exact Bool.noConfusion (((identity_iff _).mp idR).1 () true false (every _) (every _))
  · exact Nat.lt_irrefl 1 (directed path)

theorem fading (b : Bool) :
    Continuous transplant original (later b) ∧ ¬ Direct transplant original (later b) ∧
    transplant.record (child b) = transplant.record imitation ∧
    ¬ Direct transplant original imitation := by
  refine ⟨.add (.step (first_link b)) (y := child b) ?_, ?_, rfl, fun h => h.2.1⟩
  · exact ⟨(by decide : 1 < 2), rfl, 1, .inr rfl, rfl⟩
  · rintro ⟨_, _, i, a, d⟩
    have zero : i = 0 := a
    have one : i = 1 := d
    omega

/-- In the concrete operation, an assessment may inspect the whole
    surgery and the branch's inherited records, but lacks a bare
    left-right marker. This is a substantive impartiality constraint. -/
def byProfile (weigh : (Bool → Prop) → (Nat → Prop) → Prop) : Concern Bool :=
  fun s b => s b ∧ weigh s (transplant.record (child b))

theorem transplant_value (weigh : (Bool → Prop) → (Nat → Prop) → Prop)
    (single : OneSuccess (byProfile weigh)) (more : PreservesSome (byProfile weigh)) :
    ¬ IdentityReading (SurvivesAs (byProfile weigh) (heirs ())) := by
  have live : heirs () = both := by
    funext b
    exact propext ⟨fun _ => True.intro, fun _ => operation.1 b⟩
  rw [live]
  exact fair_survival _ single more Iff.rfl

theorem profile_witness :
    OneSuccess (byProfile (fun _ record => record 0)) ∧
    PreservesEach (byProfile (fun _ record => record 0)) ∧
    PreservesSome (byProfile (fun _ record => record 0)) := by
  refine ⟨fun _ => ⟨rfl, .inl rfl⟩, ?_, ?_⟩
  · exact fun _ _ sub _ h => ⟨sub _ h.1, h.2⟩
  · rintro _ _ sub ⟨b, h⟩
    exact ⟨b, sub _ h.1, h.2⟩

end Reconstruction

end Philosophy.Arguments.Fission
end
