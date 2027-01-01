module

public import Philosophy.Arguments.Fission.Reconstruction

/-!
# Parfit — Personal identity and fission

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Fission

/-!
## Alternative premises

Can a comparative score replace arbitrary priority after fission?
-/

namespace Alternatives
open Reconstruction
def best (f : Bool → Nat) : Concern Bool := fun s x =>
  s x ∧ ∀ y, s y → f y ≤ f x
def uniqueBest (f : Bool → Nat) : Concern Bool := fun s x =>
  s x ∧ ∀ y, s y → y ≠ x → f y < f x

theorem at_both (f : Bool → Nat) (x : Bool) :
    (best f both x ↔ f (!x) ≤ f x) ∧
    (uniqueBest f both x ↔ f (!x) < f x) := by
  cases x <;> simp [best,uniqueBest,both,Bool.forall_bool]

theorem identity (f : Bool → Nat) (s : Bool → Prop) :
    IdentityReading (SurvivesAs (uniqueBest f) s) := by
  apply (identity_iff _).mpr
  refine ⟨?_,fun _ _ _ _ _ => rfl⟩
  intro _ y z hy hz
  apply Classical.byContradiction
  intro ne
  exact Nat.lt_asymm (hy.2 z hz.1 (Ne.symm ne)) (hz.2 y hy.1 ne)

theorem boundary (f : Bool → Nat) :
    (IdentityReading (SurvivesAs (best f) both) ↔ f false ≠ f true) ∧
    ((∃ x, uniqueBest f both x) ↔ f false ≠ f true) := by
  constructor
  · constructor
    · intro i eq
      have l := (at_both f false).1.mpr (Nat.le_of_eq eq.symm)
      have r := (at_both f true).1.mpr (Nat.le_of_eq eq)
      exact Bool.false_ne_true (((identity_iff _).mp i).1 () false true l r)
    · intro ne
      apply (identity_iff _).mpr
      refine ⟨?_,fun _ _ _ _ _ => rfl⟩
      intro _ y z a b
      have e := Nat.le_antisymm (b.2 y trivial) (a.2 z trivial)
      cases y <;> cases z <;> simp_all
  · simp only [Bool.exists_bool, (at_both f _).2, Bool.not_false, Bool.not_true]
    omega

theorem displacement (f : Bool → Nat) (x : Bool) (stronger : f x < f (!x)) :
    uniqueBest f (Reconstruction.singleton x) x ∧ ¬ uniqueBest f both x ∧
    ¬ best f both x ∧ uniqueBest f both (!x) := by
  refine ⟨⟨rfl,fun _ h ne => (ne h).elim⟩,
    fun h => Nat.lt_asymm stronger ((at_both f x).2.mp h),
    fun h => Nat.not_le_of_gt stronger ((at_both f x).1.mp h), (at_both f (!x)).2.mpr ?_⟩
  simpa using stronger
theorem tie : (∀ x, best (fun _ => 1) both x) ∧
     (∀ x, ¬ uniqueBest (fun _ => 1) both x) ∧
     ¬ IdentityReading (SurvivesAs (best (fun _ => 1)) both) :=
  ⟨fun x => (at_both _ x).1.mpr (Nat.le_refl _),
    fun x h => Nat.lt_irrefl 1 ((at_both _ x).2.mp h),
    fun h => (boundary _).1.mp h rfl⟩

end Alternatives

/-!
## Boundary case

Can adjacent stages settle which persons continue through division and reunion?
-/

namespace Boundary
open Reconstruction
variable {A B C P : Type}

def link (a : P → A) (c : P → C) (x : A) (z : C) :=
  ∃ p, a p = x ∧ c p = z
def chain (r : A → B → Prop) (s : B → C → Prop) (x : A) (z : C) :=
  ∃ y, r x y ∧ s y z

theorem criterion (a : P → A) (b : P → B) (c : P → C) :
    (∀ x z, chain (link a b) (link b c) x z ↔ link a c x z) ↔
    (∀ p q, b p = b q → ∃ r, a r = a p ∧ c r = c q) := by
  constructor
  · intro h p q e
    exact (h _ _).mp ⟨b p,⟨p,rfl,rfl⟩,q,e.symm,rfl⟩
  · intro close x z
    constructor
    · rintro ⟨_,⟨p,rfl,rfl⟩,q,e,rfl⟩
      exact close p q e.symm
    · rintro ⟨p,rfl,rfl⟩
      exact ⟨b p,⟨p,rfl,rfl⟩,p,rfl,rfl⟩

def shared (_ : Bool) := ()
def direct := link (@id Bool) (@id Bool)
def merged := chain (link (@id Bool) shared) (link shared (@id Bool))

theorem confusion :
    IdentityReading direct ∧ ¬ IdentityReading merged ∧
    TrackReading merged ∧ merged false true ∧ ¬ direct false true := by
  have h : ∀ x y, merged x y :=
    fun x y => ⟨(),⟨x,rfl,rfl⟩,y,rfl,rfl⟩
  refine ⟨⟨Bool,id,id,fun _ _ e => e,fun _ _ e => e,?_⟩,
    fun e => Bool.noConfusion ((identity_iff _).mp e |>.1 false _ _ (h false false)
      (h false true)),tracks _,h _ _,?_⟩
  · intro x y
    exact ⟨fun ⟨_,a,b⟩ => a.symm.trans b,fun e => ⟨x,rfl,e⟩⟩
  · rintro ⟨p,e,f⟩
    exact Bool.noConfusion (e.symm.trans f)

theorem different_pairing :
    (∀ x y, link shared (@id Bool) x y ↔ link shared Bool.not x y) ∧
    link (@id Bool) Bool.not false true ∧ ¬ direct false true := by
  refine ⟨?_,⟨false,rfl,rfl⟩,confusion.2.2.2.2⟩
  rintro ⟨⟩ y
  exact ⟨fun _ => ⟨!y,rfl,Bool.not_not y⟩,fun _ => ⟨y,rfl,rfl⟩⟩

theorem no_sharing (a : P → A) (b : P → B) (c : P → C) (unique : OneToOne b) :
    ∀ x z, chain (link a b) (link b c) x z ↔ link a c x z :=
  (criterion a b c).mpr fun p q h => ⟨p,rfl,congrArg c (unique p q h)⟩

theorem shared_yet_complete :
    ∀ x z, chain (link (@Prod.fst Bool Bool) (fun _ => ()))
      (link (fun _ => ()) (@Prod.snd Bool Bool)) x z ↔ merged x z := by
  exact fun x z => ⟨fun _ => ⟨(),⟨x,rfl,rfl⟩,z,rfl,rfl⟩,
    fun _ => ⟨(),⟨(x,z),rfl,rfl⟩,(x,z),rfl,rfl⟩⟩

def split (B : Type) (_ : Unit) (_ : B) := True
def reunion (B : Type) (_ : B) (_ : Unit) := True

theorem whole_history (B : Type) :
    (IdentityReading (split B) ∧ IdentityReading (reunion B)) ↔
      ∀ i j : B, i = j := by
  constructor
  · exact fun h i j => ((identity_iff _).mp h.1).1 () i j trivial trivial
  · intro h
    exact ⟨(identity_iff _).mpr ⟨fun _ i j _ _ => h i j,fun _ _ _ _ _ => rfl⟩,
      (identity_iff _).mpr ⟨fun _ _ _ _ _ => rfl,fun i j _ _ _ => h i j⟩⟩

theorem reunited :
    IdentityReading (chain (split Bool) (reunion Bool)) ∧
    ¬ IdentityReading (split Bool) ∧ ¬ IdentityReading (reunion Bool) ∧
    IdentityReading (split Unit) ∧ IdentityReading (reunion Unit) := by
  exact ⟨(identity_iff _).mpr ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,
    fun h => Bool.noConfusion (((identity_iff _).mp h).1 () false true trivial trivial),
    fun h => Bool.noConfusion (((identity_iff _).mp h).2 false true () trivial trivial),
    (whole_history Unit).mpr (fun _ _ => rfl)⟩
end Boundary

/-!
## Related arguments

Does the account of quasi-memory justify counting both recipients of a divided brain?
-/

namespace Exchange

open Reconstruction
variable {B E X : Type}

-- A single predecessor. Each test concerns one specified remembered scene.
structure Memory (B E X : Type) where
  seems : B → Prop
  lived : E → Prop
  matchesScene : E → B → Prop
  transmitted : E → B → Prop
  presentIn : E → X → Prop
  family : X → Prop
  recalledAsFamily : B → X → Prop

def similar (f : Memory B E X) (b : B) :=
  f.seems b ∧ ∃ e, f.lived e ∧ f.matchesScene e b
def link (f : Memory B E X) (b : B) (e : E) :=
  f.lived e ∧ f.matchesScene e b ∧ f.transmitted e b
def quasi (f : Memory B E X) (b : B) :=
  f.seems b ∧ ∃ e, link f b e
def own (f : Memory B E X) (same : Unit → B → Prop) (b : B) :=
  quasi f b ∧ same () b

-- Reading the report as the subject's own memory imports identity.
theorem prior (f : Memory B E X) {same : Unit → B → Prop} (idR : IdentityReading same)
    {l r : B} (left : own f same l) (right : own f same r) : l = r :=
  ((identity_iff _).mp idR).1 () l r left.2 right.2

theorem retention (f : Memory B E X) :
    (∃ same, IdentityReading same ∧ ∀ b, quasi f b → own f same b) ↔
      ∀ l r, quasi f l → quasi f r → l = r := by
  constructor
  · rintro ⟨_,h,p⟩ l r hl hr
    exact prior f h (p l hl) (p r hr)
  intro only
  exact ⟨fun _ b => quasi f b,
    (identity_iff _).mpr ⟨fun _ => only,fun _ _ _ _ _ => rfl⟩,fun _ h => ⟨h,h⟩⟩

-- The surgery model uses the proposed memory criterion to supply the
-- successful branches. Other psychological capacities are held constant.
def verdict (s : B → Prop) (care : Concern B) (l r : B) :=
  care s l ∧ care s r ∧ ¬ IdentityReading (SurvivesAs care s)

theorem surgery (s : B → Prop) (care : Concern B)
    (single : OneSuccess care) (persist : PreservesEach care)
    {l r : B} (left : s l) (right : s r) (ne : l ≠ r) : verdict s care l r :=
  double_success care single persist s left right ne

theorem neutral (f : Memory B E X) {l r : B} (hl : quasi f l) (hr : quasi f r)
    (ne : l ≠ r) :
    verdict (quasi f) regard l r ∧
    ¬ ∃ same, IdentityReading same ∧ ∀ b, quasi f b → own f same b :=
  ⟨surgery _ _ direct_concern.1 direct_concern.2 hl hr ne,
    fun h => ne ((retention _).mp h l r hl hr)⟩

-- Film and meal were experienced. Only the film matches the report.
def visit (trace context : Bool → Prop) : Memory Bool Bool Bool :=
  ⟨fun _ => True,fun _ => True,fun e _ => e = true,
    fun e b => e = false ∨ trace b,fun _ _ => True,fun x => x = true,
    fun b x => context b ∧ x = true⟩

theorem genuine (t c : Bool → Prop) (b : Bool) :
    quasi (visit t c) b ↔ t b := by
  simp [quasi,link,visit]

theorem mislinked :
    let f := visit (fun _ => False) both
    ∀ b, similar f b ∧ (∃ e, f.lived e ∧ f.transmitted e b) ∧ ¬ quasi f b := by
  intro f b
  exact ⟨⟨trivial,true,trivial,rfl⟩,⟨false,trivial,.inl rfl⟩,fun h => (genuine ..).mp h⟩

def ties (f : Memory B E X) (b : B) (e : E) :=
  ∀ x, f.presentIn e x → (f.recalledAsFamily b x ↔ f.family x)
def rich (f : Memory B E X) (b : B) :=
  f.seems b ∧ ∃ e, link f b e ∧ ties f b e

theorem family_test (t c : Bool → Prop) (b : Bool) :
    rich (visit t c) b ↔ t b ∧ c b := by
  constructor
  · rintro ⟨h,e,k,l⟩
    exact ⟨(genuine ..).mp ⟨h,e,k⟩,((l true trivial).mpr rfl).1⟩
  intro h
  exact ⟨trivial,true,⟨trivial,rfl,.inr h.1⟩,
    fun _ _ => ⟨fun z => z.2,fun eq => ⟨h.2,eq⟩⟩⟩

theorem context :
    let bare := visit both (fun _ => False)
    let full := visit both both
    verdict (quasi bare) regard false true ∧ (∀ b, ¬ rich bare b) ∧
    verdict (rich full) regard false true ∧
    ¬ verdict (rich full) lone false true := by
  intro bare full
  have h (b) : quasi bare b := (genuine ..).mpr trivial
  have k (b) : rich full b := (family_test ..).mpr ⟨trivial,trivial⟩
  exact ⟨(neutral _ (h false) (h true) Bool.false_ne_true).1,
    fun _ z => ((family_test ..).mp z).2,
    surgery _ _ direct_concern.1 direct_concern.2 (k false) (k true) Bool.false_ne_true,
    fun z => z.2.2 (lone_cost.2.1 _)⟩

def personal (f : Memory B E X) (father : B → X → Prop) (b : B) :=
  rich f b ∧ ∀ x, f.recalledAsFamily b x → father b x

theorem own_family {father : Bool → Bool → Prop}
    (only : ∀ a b, father a true → father b true → a = b) :
    IdentityReading (SurvivesAs regard (personal (visit both both) father)) := by
  apply (identity_iff _).mpr
  exact ⟨fun _ a b h k => only a b (h.2 true ⟨trivial,rfl⟩)
    (k.2 true ⟨trivial,rfl⟩),fun _ _ _ _ _ => rfl⟩

abbrev Surgery (B E X : Type) := (B → Prop) → Memory B E X
def invariant (op : Surgery B E X) :=
  ∀ (s t : B → Prop), (∀ b, s b → t b) → ∀ b, s b →
    ((op s).seems b ↔ (op t).seems b) ∧
    (∀ e, link (op s) b e ↔ link (op t) b e) ∧
    (∀ e, ties (op s) b e ↔ ties (op t) b e)

def qualified (op : Surgery B E X) (s : B → Prop) (b : B) := s b ∧ rich (op s) b

theorem more (op : Surgery B E X) (fixed : invariant op) (care : Concern B)
    (value : ∀ s b, care s b ↔ qualified op s b) : PreservesEach care := by
  intro s t sub b h
  obtain ⟨sb,hs,e,k,m⟩ := (value s b).mp h
  obtain ⟨eq,lk,ts⟩ := fixed s t sub b sb
  exact (value t b).mpr ⟨sub b sb,eq.mp hs,e,(lk e).mp k,(ts e).mp m⟩

def stable : Surgery Bool Bool Bool := fun _ => visit both both
def disrupted : Surgery Bool Bool Bool := fun s => visit both (lone s)

theorem intact : invariant stable ∧ OneSuccess (qualified stable) ∧
    verdict both (qualified stable) false true ∧
    OneSuccess (lone (B := Bool)) ∧ ¬ PreservesEach (lone (B := Bool)) := by
  have inv : invariant stable := fun _ _ _ _ _ => ⟨Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  have single : OneSuccess (qualified stable) :=
    fun _ => ⟨rfl,(family_test ..).mpr ⟨trivial,trivial⟩⟩
  have all := more stable inv (qualified stable) (fun _ _ => Iff.rfl)
  exact ⟨inv,single,surgery both _ single all trivial trivial Bool.false_ne_true,
    lone_cost.1,fun h => (lone_cost.2.2.1 ⟨true,h _ both (fun _ _ => trivial) true (lone_cost.1 true)⟩)⟩

theorem same_verdicts :
    OneSuccess (qualified disrupted) ∧ (∀ s b, qualified disrupted s b ↔ lone s b) ∧
    ¬ invariant disrupted ∧ ¬ PreservesEach (qualified disrupted) := by
  have eq (s b) : qualified disrupted s b ↔ lone s b :=
    ⟨fun h => ((family_test ..).mp h.2).2,
     fun h => ⟨h.1,(family_test ..).mpr ⟨trivial,h⟩⟩⟩
  have single : OneSuccess (qualified disrupted) := fun b => (eq _ b).mpr (lone_cost.1 b)
  have no : ¬ PreservesEach (qualified disrupted) :=
    fun h => lone_cost.2.2.1 ⟨true,(eq _ _).mp (h _ both (fun _ _ => trivial) true (single true))⟩
  exact ⟨single,eq,fun h => no (more disrupted h _ (fun _ _ => Iff.rfl)),no⟩

-- In the meal episode only the stranger was present. The film included the child.
def mistaken : Memory Bool Bool Bool :=
  {visit both (fun _ => False) with presentIn := fun e x => x = false ∨ e = true}

theorem different_events (b : Bool) :
    quasi mistaken b ∧ (∃ e, mistaken.transmitted e b ∧ ties mistaken b e) ∧
    ¬ rich mistaken b := by
  refine ⟨⟨trivial,true,trivial,rfl,.inr trivial⟩,⟨false,.inl rfl,?_⟩,?_⟩
  · intro x hx
    cases x <;> simp [mistaken,visit] at *
  rintro ⟨_,e,⟨_,he,_⟩,tie⟩
  exact ((tie true (.inr he)).mpr rfl).1

end Exchange

end Philosophy.Arguments.Fission
end
