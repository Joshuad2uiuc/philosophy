module

public import Philosophy.Arguments.TwinEarth.Reconstruction

/-!
# Putnam — Twin Earth

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.TwinEarth

/-!
## Alternative premises

Can ordinary Twin Earth observations tell local sampling from social deference?
-/

namespace Alternatives
open Reconstruction
abbrev Visit := Place × Place -- sample site and community
def vocab (social : Bool) : Lexicon Visit Use Fluid Fluid Scene where
  inside := fun _ => .defer
  find := fun m u => match m with
    | .defer => localStock (if social then u.2 else u.1)
    | .point => localStock u.1
  kind := id
  present := fun w _ => w = .shared

theorem same_test (b : Bool) (u v : Visit) :
    (vocab b).wide u = (vocab b).wide v ↔
      (if b then u.2 = v.2 else u.1 = v.1) := by
  rw [(vocab b).row_iff u v ⟨.shared,rfl⟩]
  rcases u with ⟨a,c⟩
  rcases v with ⟨d,e⟩
  cases b <;> cases a <;> cases c <;> cases d <;> cases e <;>
    simp [Lexicon.reference,Lexicon.anchor,vocab,localStock]

theorem identification (observed : Visit → Prop) :
    (∀ u, observed u → (vocab false).wide u = (vocab true).wide u) ↔
      ∀ u, observed u → u.1 = u.2 := by
  have same (u : Visit) : (vocab true).wide u = (vocab false).wide (u.2,u.2) := rfl
  constructor
  · intro h u hu
    exact (same_test false _ _).mp ((h u hu).trans (same u))
  · intro h u hu
    rw [same]
    exact (same_test false _ _).mpr (h u hu)

def home : Visit := (.earth,.earth)
def away : Visit := (.twin,.earth)
def visitor : Visit := (.earth,.twin)

theorem crossing :
    (vocab true).wide home = (vocab true).wide away ∧
    (vocab false).wide home ≠ (vocab false).wide away ∧
    (vocab true).wide home ≠ (vocab true).wide visitor ∧
    (vocab false).wide home = (vocab false).wide visitor :=
  ⟨rfl,fun h => Place.noConfusion ((same_test false _ _).mp h),
    fun h => Place.noConfusion ((same_test true _ _).mp h),rfl⟩

theorem retained (b : Bool) :
    Fixes (vocab b).inside (vocab b).matrix ∧
    ¬ Fixes (vocab b).inside (vocab b).wide := by
  refine ⟨(vocab b).contextual_reply.1, ?_⟩
  intro f
  have h := (same_test b home (.twin,.twin)).mp (f _ _ rfl)
  cases b <;> exact Place.noConfusion h
end Alternatives

/-!
## Boundary case

What can a later laboratory disagreement establish about the two Oscars in 1750?
-/

namespace Boundary
open Reconstruction

variable {C I S K W R : Type} (L : Lexicon C I S K W) (later : C → K)
  (report : C → R)

def tracks := ∀ c, later c = L.reference c
def common (f : K → R) := ∀ c, report c = f (later c)

theorem discovery (u v : C) (f : K → R)
    (history : tracks L later) (code : common later report f)
    (split : report u ≠ report v) (same : L.inside u = L.inside v)
    (available : ∃ w, L.present w (L.anchor u)) :
    L.primary u = L.primary v ∧ L.wide u ≠ L.wide v ∧
    ∀ {M : Type} (meaning : C → M), Fixes L.inside meaning → ¬ Fixes meaning L.wide := by
  have diff : L.reference u ≠ L.reference v := by
    intro e
    apply split
    rw [code u,code v,history u,history v,e]
  have micro : L.kind (L.find (L.inside u) u) ≠ L.kind (L.find (L.inside u) v) := by
    intro h
    apply diff
    exact h.trans (congrArg (fun i => L.kind (L.find i v)) same)
  obtain ⟨p,w,_,_,n⟩ := L.twin_earth same micro available
  exact ⟨p,w,n⟩

def archive (old : Bool → Bool) : Lexicon Bool Unit Bool Bool Unit where
  inside _ := ()
  find _ c := old c
  kind := id
  present _ _ := True

def paired := archive id
def single := archive (fun _ => true)

theorem correction :
    tracks paired id ∧ common id Bool.not Bool.not ∧
    (∀ c, (!c) ≠ paired.reference c) ∧ paired.wide true ≠ paired.wide false ∧
    paired.primary true = paired.primary false := by
  have h := discovery paired id Bool.not true false Bool.not (fun _ => rfl)
    (fun _ => rfl) (fun h => Bool.noConfusion h) rfl ⟨(),True.intro⟩
  refine ⟨fun _ => rfl,fun _ => rfl,?_,h.2.1,h.1⟩
  rintro (_|_) eq <;> cases eq

theorem replacement :
    common id id (id : Bool → Bool) ∧ ¬ tracks single id ∧
    (∀ c, single.inside c = paired.inside c) ∧
    single.wide true = single.wide false ∧ paired.wide true ≠ paired.wide false :=
  ⟨fun _ => rfl,fun h => Bool.noConfusion (h false),fun _ => rfl,rfl,correction.2.2.2.1⟩

theorem divergent_codes :
    tracks single (fun _ => true) ∧
    (∀ c : Bool, ∃ f : Bool → Bool, (!c) = f true) ∧
    ¬ ∃ f, common (fun _ => true) Bool.not f := by
  refine ⟨fun _ => rfl,fun c => ⟨fun _ => !c,rfl⟩,?_⟩
  rintro ⟨f,h⟩
  exact Bool.noConfusion ((h true).trans (h false).symm)

theorem agreement :
    tracks paired id ∧ common (id : Bool → Bool) (fun _ => true) (fun _ => true) ∧
    paired.wide true ≠ paired.wide false :=
  ⟨fun _ => rfl,fun _ => rfl,correction.2.2.2.1⟩

def coarse (k : Option Bool) := k.isSome

theorem three_kinds :
    coarse (some true) = coarse (some false) ∧
    coarse (some true) ≠ coarse none ∧
    (some false : Option Bool) ≠ some true :=
  ⟨rfl,fun h => Bool.noConfusion h,fun h => Bool.noConfusion (Option.some.inj h)⟩

theorem preserved_class (u v : C) (f : K → R)
    (preserved : ∀ c, f (later c) = f (L.reference c))
    (code : common later report f) (split : report u ≠ report v)
    (same : L.inside u = L.inside v) (available : ∃ w, L.present w (L.anchor u)) :
    L.wide u ≠ L.wide v := by
  have old : common L.reference report f := fun c => (code c).trans (preserved c)
  exact (discovery L L.reference report u v f (fun _ => rfl) old split same available).2.1

def old3 : Lexicon Bool Unit (Option Bool) (Option Bool) Unit where
  inside _ := ()
  find _ c := if c then some true else none
  kind := id
  present _ _ := True

def new3 (c : Bool) := if c then some false else none

theorem strict :
    ¬ tracks old3 new3 ∧ (∀ c, coarse (new3 c) = coarse (old3.reference c)) ∧
    old3.wide true ≠ old3.wide false := by
  have h : ∀ c, coarse (new3 c) = coarse (old3.reference c) := by
    rintro (_|_) <;> rfl
  exact ⟨fun g => three_kinds.2.2 (g true),h,
    preserved_class old3 new3 (coarse ∘ new3) true false coarse h (fun _ => rfl)
      (fun e => Bool.noConfusion e) rfl ⟨(),True.intro⟩⟩

end Boundary

/-!
## Related arguments

When can extending water from a local sample be represented by equality of kinds?
-/

namespace Exchange
open Reconstruction
variable {S : Type}
def stable (E : S → Prop) (L : S → S → Prop) :=
  ∀ x y, E x → E y → L x y → L x = L y
def overlap (E : S → Prop) (L : S → S → Prop) :=
  ∀ x y z, E x → E y → L x z → L y z → L x = L y
def classifies {K : Type} (E : S → Prop) (L : S → S → Prop) (k : S → K) :=
  ∀ x, E x → ∀ z, L x z ↔ k x = k z
def profile (E : S → Prop) (L : S → S → Prop) (z x : S) := E x ∧ L x z
variable (E : S → Prop) (L : S → S → Prop)
theorem exact_kind (self : ∀ x, E x → L x x) :
    (∃ K : Type, ∃ k : S → K, classifies E L k) ↔ overlap E L := by
  constructor
  · rintro ⟨K,k,c⟩ x y z ex ey a b
    have e := ((c x ex z).mp a).trans ((c y ey z).mp b).symm
    funext s
    apply propext
    rw [c x ex,c y ey,e]
  intro h
  refine ⟨S → Prop,profile E L,?_⟩
  intro x ex z
  constructor
  · intro xz
    funext i
    apply propext
    constructor
    · rintro ⟨ei,ix⟩
      exact ⟨ei,by rw [h i x x ei ex ix (self x ex)]; exact xz⟩
    · rintro ⟨ei,iz⟩
      exact ⟨ei,by rw [h i x z ei ex iz xz]; exact self x ex⟩
  · intro e
    have pos : profile E L x x := ⟨ex,self x ex⟩
    rw [e] at pos
    exact pos.2

theorem replace (self : ∀ x, E x → L x x) (h : overlap E L) : stable E L :=
  fun x y ex ey b => h x y y ex ey b (self y ey)

theorem all_allowed (self : ∀ x, L x x) :
    stable (fun _ => True) L ↔ ∃ K : Type, ∃ k : S → K, classifies (fun _ => True) L k := by
  rw [exact_kind _ _ (fun x _ => self x)]
  constructor
  · intro h x y z _ _ p q
    exact (h x z trivial trivial p).trans (h y z trivial trivial q).symm
  exact replace _ _ (fun x _ => self x)

def most (a b c : S) (r : S → Prop) :=
  (r a ∧ r b) ∨ (r a ∧ r c) ∨ (r b ∧ r c)
theorem shared_stock (a b c x y : S) (ex : E x) (ey : E y)
    (p : most a b c (L x)) (q : most a b c (L y)) (h : overlap E L) :
    L x = L y := by
  rcases p with h1|h1|h1 <;> rcases q with h2|h2|h2 <;>
    first | exact h _ _ _ ex ey h1.1 h2.1 | exact h _ _ _ ex ey h1.1 h2.2 |
      exact h _ _ _ ex ey h1.2 h2.1 | exact h _ _ _ ex ey h1.2 h2.2
abbrev Sample := Option (Bool × Bool)
def core (x : Sample) := x.map Prod.fst
def pureSample (x : Sample) := core x ≠ none
def close (x y : Sample) := core x = core y ∨ core x = none ∨ core y = none
def point (c : Bool) : Sample := some (c,false)
def twin (c : Bool) : Sample := some (c,true)
def blend (p : Sample → Prop) := most (point true) none (point false) p
def cues (_ : Bool) := ()
theorem blend_case :
    stable pureSample close ∧
    (∀ i, blend (close (point i))) ∧
    ¬(∃ K : Type, ∃ k : Sample → K, classifies pureSample close k) ∧
    ¬stable (fun _ => True) close ∧
    (∀ M : Type, ∀ m : Bool → M, Fixes cues m → ¬ Fixes m (fun i => close (point i))) := by
  have maj : ∀ i, blend (close (point i)) := by
    intro i
    cases i <;> simp [blend,most,close,point,core]
  have dif : close (point true) ≠ close (point false) := by
    intro e
    have h : close (point true) (point true) := .inl rfl
    rw [e] at h
    simp [close,point,core] at h
  refine ⟨?_,maj,?_,?_,fun _ _ h enough => dif (enough _ _ (h true false rfl))⟩
  · rintro x y ex ey (e|u|u)
    · funext z; simp [close,e]
    · exact False.elim (ex u)
    exact False.elim (ey u)
  · intro k
    exact dif (shared_stock pureSample close _ _ _ _ _
      (by simp [pureSample,point,core]) (by simp [pureSample,point,core]) (maj true) (maj false)
      ((exact_kind _ _ (fun _ _ => .inl rfl)).mp k))
  · intro h
    exact dif ((h (point true) none trivial trivial (.inr (.inr rfl))).trans
      (h (point false) none trivial trivial (.inr (.inr rfl))).symm)

theorem replacement (i : Bool) :
    point i ≠ twin i ∧ close (point i) (twin i) ∧ close (point i) = close (twin i) :=
  ⟨by simp [point,twin],.inl rfl,blend_case.1 _ _ (by simp [pureSample,core,point])
    (by simp [pureSample,core,twin]) (.inl rfl)⟩

def localStock (i : Bool) := most (point i) (twin i) none
def broad (s : Sample) := (core s).isSome
def agrees {K : Type} (k : Sample → K) (s t : Sample) := k s = k t
def dictionary {K : Type} (k : Sample → K) : Lexicon Bool Unit Sample K Unit :=
  ⟨cues,fun _ => point,k,fun _ _ => True⟩
theorem stocks (i : Bool) :
    ¬blend (agrees core (point i)) ∧ blend (agrees broad (point i)) ∧
    localStock i (agrees core (point i)) ∧ ¬localStock i (agrees core (point (!i))) ∧
    localStock i (agrees broad (point i)) ∧ ¬agrees broad (point i) none := by
  cases i <;> simp [blend,agrees,localStock,point,twin,core,broad,most]

theorem twins :
    (dictionary core).primary true = (dictionary core).primary false ∧
    (dictionary core).wide true ≠ (dictionary core).wide false ∧
    (∀ {M : Type} (m : Bool → M), Fixes cues m → ¬Fixes m (dictionary core).wide) ∧
    Fixes cues (dictionary broad).wide ∧
    Fixes cues (dictionary core).matrix := by
  have split := (dictionary core).twin_earth (u:=true) (v:=false)
    rfl (by simp [dictionary,point,core]) ⟨(),trivial⟩
  refine ⟨split.1,split.2.1,split.2.2.2.2,?_,(dictionary core).contextual_reply.1⟩
  intro u v _
  exact ((dictionary broad).row_iff u v ⟨(),trivial⟩).mpr rfl
end Exchange

end Philosophy.Arguments.TwinEarth
end
