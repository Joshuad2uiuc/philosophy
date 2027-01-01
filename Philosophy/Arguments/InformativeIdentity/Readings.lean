module

public import Philosophy.Arguments.InformativeIdentity.Reconstruction
import Philosophy.Logic.Paths

/-!
# Frege — Informative identity

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.InformativeIdentity

/-!
## Alternative premises

Can every one-name report miss an informative identity?
-/

namespace Alternatives
open Reconstruction
variable {M D : Type}
def possible (I : State M D) (a : M) (x : D) := ∃ h, I h ∧ h a = x
def unary (I : State M D) (a : M) (Q : D → Prop) := ∀ h, I h → Q (h a)

theorem unary_iff (I : State M D) (a b : M) :
    (∀ Q, unary I a Q ↔ unary I b Q) ↔
    ∀ x, possible I a x ↔ possible I b x := by
  constructor
  · intro h x
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (h (possible I b)).mpr (fun g hg => ⟨g,hg,rfl⟩) f hf
    · rintro ⟨f, hf, rfl⟩
      exact (h (possible I a)).mp (fun g hg => ⟨g,hg,rfl⟩) f hf
  · intro h Q
    constructor
    · intro yes f hf
      obtain ⟨g, hg, eq⟩ := (h _).mpr ⟨f,hf,rfl⟩
      exact eq ▸ yes g hg
    · intro yes f hf
      obtain ⟨g, hg, eq⟩ := (h _).mp ⟨f,hf,rfl⟩
      exact eq ▸ yes g hg

def prior : State Bool Bool := fun _ => True
def actual (_ : Bool) := true

theorem hidden :
    prior actual ∧ actual false = actual true ∧ informative prior false true ∧
    (∀ Q, unary prior false Q ↔ unary prior true Q) ∧
    (∀ Q, unary (learn prior false true) false Q ↔ unary prior false Q) := by
  refine ⟨True.intro, rfl, ⟨fun _ h => h.1, ?_⟩, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (h id True.intro).2
  · apply (unary_iff _ _ _).mpr
    intro x
    exact ⟨fun _ => ⟨fun _ => x,True.intro,rfl⟩, fun _ => ⟨fun _ => x,True.intro,rfl⟩⟩
  · intro Q
    exact ⟨fun h f _ => h (fun _ => f false) ⟨True.intro,rfl⟩,fun h f hf => h f hf.1⟩
-- Literal implication rendered with the frozen negation and conjunction.
def lit (_ : Nat) (x : Bool) := x = true
def impliesLit (a b : Bool) : Content Bool :=
  .deny (.both (.has 0 a) (.deny (.has 0 b)))
def bothWays : State Bool Bool := fun h => h false = true ∨ h true = true
def oneWay : State Bool Bool := fun h => h true = true

theorem symmetric :
    bothWays actual ∧ informative bothWays false true ∧
    (∀ Q, unary bothWays false Q ↔ unary bothWays true Q) ∧
    accepts lit bothWays (impliesLit false false) ∧
    ¬accepts lit bothWays (impliesLit false true) ∧
    direct lit actual bothWays (render actual (impliesLit false true)) := by
  have self : accepts lit bothWays (impliesLit false false) :=
    fun _ _ h => h.2 h.1
  refine ⟨Or.inl rfl, ⟨fun _ h => h.1, ?_⟩, ?_, self, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (h id (Or.inr rfl)).2
  · apply (unary_iff _ _ _).mpr
    intro x
    exact ⟨fun _ => ⟨fun i => if i then x else true, Or.inl rfl, rfl⟩,
      fun _ => ⟨fun i => if i then true else x, Or.inr rfl, rfl⟩⟩
  · intro h
    exact h Bool.not (Or.inl rfl) ⟨rfl, fun e => Bool.noConfusion e⟩
  · exact ⟨impliesLit false false, rfl, self⟩

theorem directional :
    oneWay actual ∧ informative oneWay false true ∧
    accepts lit oneWay (impliesLit false true) ∧
    ¬accepts lit oneWay (impliesLit true false) := by
  refine ⟨rfl, ⟨fun _ h => h.1, fun h => Bool.noConfusion (h id rfl).2⟩,
    fun _ h bad => bad.2 h, ?_⟩
  intro h
  exact h id rfl ⟨rfl, fun e => Bool.noConfusion e⟩
end Alternatives

/-!
## Boundary case

What if the observer actually denies that the evening star is lit?
-/

namespace Boundary
open Reconstruction

open Mode Object
def conflict (I : State Mode Object) : Prop :=
  accepts sunlight I (lit morning) ∧ accepts sunlight I (.deny (lit evening))
def error : State Mode Object := fun h => h = mistake

theorem withholding :
    ¬ accepts sunlight prior (lit evening) ∧
    ¬ accepts sunlight prior (.deny (lit evening)) ∧
    (∀ I, conflict I → ¬ I actual) :=
  ⟨venus_test.2.2.2.2.1, fun h => h actual rfl rfl,
    fun _ h admitted => h.2 actual admitted rfl⟩

theorem positive :
    conflict error ∧ informative error morning evening ∧
    direct sunlight actual error (render actual (lit morning)) ∧
    direct sunlight actual error (.deny (render actual (lit morning))) := by
  have a : accepts sunlight error (lit morning) := by rintro _ rfl; exact rfl
  have b : accepts sunlight error (.deny (lit evening)) := by
    rintro _ rfl
    intro h
    cases (show lamp = venus from h)
  refine ⟨⟨a,b⟩, ⟨fun _ m => m.1, ?_⟩, ⟨_,rfl,a⟩, ⟨.deny (lit evening),rfl,b⟩⟩
  intro sub
  cases (show venus = lamp from (sub mistake rfl).2)

theorem empty_update (I : State Mode Object) (c : conflict I) :
    (∀ h, ¬ learn I morning evening h) ∧
    (∀ t, accepts sunlight (learn I morning evening) t) := by
  have no : ∀ h, ¬ learn I morning evening h := by
    intro h l
    exact c.2 h l.1 (l.2.symm.trans (c.1 h l.1))
  exact ⟨no, fun _ h l => (no h l).elim⟩

def retain (m : Mode) : State Mode Object :=
  learn (fun h => h m = mistake m) morning evening

theorem revisions (m : Mode) :
    retain m (fun _ => mistake m) ∧
    interchangeable sunlight (retain m) morning evening ∧
    (∀ h, retain m h → ∀ x, h x = mistake m) := by
  refine ⟨⟨rfl,rfl⟩,(substitution _ _ _ _).mpr (fun _ h => h.2), ?_⟩
  intro h a x
  have eq : h morning = h evening := a.2
  have keep : h m = mistake m := a.1
  cases m <;> cases x <;> first | exact keep | exact eq.trans keep | exact eq.symm.trans keep

theorem outcomes :
    accepts sunlight (retain morning) (lit evening) ∧
    accepts sunlight (retain evening) (.deny (lit morning)) ∧
    retain morning actual ∧ ¬ retain evening actual ∧
    ¬ (∃ h, retain morning h ∧ retain evening h) := by
  refine ⟨fun h m => (revisions morning).2.2 h m evening, ?_,
    ⟨rfl,rfl⟩, fun h => ?_, ?_⟩
  · intro h m y
    cases (((revisions evening).2.2 h m morning).symm.trans (show h morning = venus from y)
       : lamp = venus)
  · cases (show venus = lamp from h.1)
  · rintro ⟨h,a,b⟩
    cases (show venus = lamp from ((revisions morning).2.2 h a evening).symm.trans b.1)

def openRepair : State Mode Object := fun h => ∃ m, retain m h

theorem unsettled :
    accepts sunlight openRepair (.same morning evening) ∧ openRepair actual ∧
    ¬ accepts sunlight openRepair (lit evening) ∧
    ¬ accepts sunlight openRepair (.deny (lit evening)) ∧
    ¬ informative openRepair morning evening := by
  have same : accepts sunlight openRepair (.same morning evening) :=
    fun _ ⟨_,h⟩ => h.2
  have adm : openRepair actual := ⟨morning,outcomes.2.2.1⟩
  refine ⟨same,adm,?_,fun h => h actual adm rfl,
    fun n => n.2 (fun h m => ⟨m,same h m⟩)⟩
  intro h
  cases (show lamp = venus from h _ ⟨evening,(revisions evening).1⟩)

theorem guises (known : Mode → Prop) (am : known morning) (pm : known evening) :
    ((∃ m, known m ∧ accepts sunlight error (lit m)) ∧
     (∃ m, known m ∧ accepts sunlight error (.deny (lit m)))) ∧
    ¬ ∃ m, known m ∧ accepts sunlight error (lit m) ∧
      accepts sunlight error (.deny (lit m)) :=
  ⟨⟨⟨_,am,positive.1.1⟩,⟨_,pm,positive.1.2⟩⟩,
    fun ⟨_,_,a,b⟩ => b mistake rfl (a mistake rfl)⟩
end Boundary

/-!
## Related arguments

Does the same public name determine the thought accepted on every occasion?
-/

namespace Exchange
open Reconstruction
variable {U : Type}
abbrev Person := Bool × Bool
def music (_ : Nat) (p : Person) : Prop := p.1 = true

inductive Path (L : U → U → Prop) : U → U → Prop
  | here (i : U) : Path L i i
  | link {i j : U} (h : L i j) : Path L i j
  | back {i j : U} : Path L i j → Path L j i
  | via {i j k : U} : Path L i j → Path L j k → Path L i k

structure Record (U : Type) where
  link : U → U → Prop
  assent : U → Prop
  deny : U → Prop

variable (R : Record U)
def state : State U Person := fun f =>
  (∀ i j, R.link i j → f i = f j) ∧
  (∀ i, R.assent i → (f i).1 = true) ∧
  (∀ i, R.deny i → (f i).1 = false)
def live := ∃ f, state R f
def marked (i : U) := ∃ j, R.assent j ∧ Path R.link j i
theorem along (f : U → Person) (h : state R f) (i j : U)
    (p : Path R.link i j) : f i = f j := by
  have same : Equivalence (fun a b => f a = f b) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  exact Logic.Paths.respects (s := fun a b => f a = f b) same h.1 ((Logic.Paths.reversible Path.rec).mp p)
open Classical in
noncomputable def basic (i : U) : Person := (decide (marked R i),false)

theorem fit (disjoint : ∀ i, R.deny i → ¬marked R i) : state R (basic R) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i j e
    have ok : marked R i ↔ marked R j := by
      constructor
      · rintro ⟨k,a,p⟩
        exact ⟨k,a,.via p (.link e)⟩
      · rintro ⟨k,a,p⟩
        exact ⟨k,a,.via p (.back (.link e))⟩
    simp [basic,ok]
  · intro i a
    exact decide_eq_true (show marked R i from ⟨i,a,.here i⟩)
  · intro i a
    exact decide_eq_false (disjoint i a)

theorem viable : live R ↔ ∀ i, R.deny i → ¬marked R i := by
  constructor
  · rintro ⟨f,h⟩ i n ⟨j,y,p⟩
    have a := h.2.1 j y
    rw [along _ _ h j i p,h.2.2 i n] at a
    contradiction
  exact fun h => ⟨_,fit R h⟩

theorem positive (v : live R) (x : U) :
    accepts music (state R) (.has 0 x) ↔ marked R x := by
  constructor
  · intro h
    have a : (basic R x).1 = true := h _ (fit _ ((viable R).mp v))
    simpa [basic] using a
  · rintro ⟨j,y,p⟩ f h
    change (f x).1 = true
    rw [←along _ _ h _ _ p]
    exact h.2.1 j y

theorem linked (v : live R) (a b : U) :
    interchangeable music (state R) a b ↔ Path R.link a b := by
  classical
  rw [substitution]
  constructor
  · intro all
    obtain ⟨f,h⟩ := v
    let g := fun t => ((f t).1, decide (Path R.link a t))
    have good : state R g := by
      refine ⟨?_,h.2⟩
      intro i j e
      have eq : Path R.link a i ↔ Path R.link a j :=
        ⟨fun p => .via p (.link e),fun p => .via p (.back (.link e))⟩
      simp [g,h.1 _ _ e,eq]
    have q := congrArg Prod.snd (all g good)
    have refl : Path R.link a a := .here _
    simpa [g,refl] using q
  exact fun p f h => along _ _ h _ _ p

theorem news (v : live R) (a b : U) :
    informative (state R) a b ↔ ¬Path R.link a b := by
  rw [information music, linked R v]

abbrev Token := Option Bool
def recital : Token := some true
def office : Token := some false
def publicName (_ : Token) : Person := (true,false)
def file (L : Token → Token → Prop) : Record Token :=
  ⟨L, fun i => i = recital, fun i => i = office⟩
def role (b : Bool) (i : Token) := i.getD b
def sharing (b : Bool) := file (fun i j => role b i = role b j)
def fresh := file Eq
theorem spell : ¬live (file (fun i j => publicName i = publicName j)) := by
  intro h
  exact (viable _).mp h office rfl ⟨recital,rfl,.link rfl⟩
theorem open_file (b : Bool) :
    state (sharing b) (fun i => (role b i,false)) ∧
    state fresh (fun i => (role b i,false)) := by
  have common :
      (∀ i, i = recital → role b i = true) ∧
      (∀ i, i = office → role b i = false) := by
    constructor <;> rintro _ rfl <;> rfl
  constructor
  · exact ⟨fun _ _ h => congrArg (fun x => (x,false)) h, common⟩
  · refine ⟨?_,common⟩
    intro i j e
    change i = j at e
    rw [e]

theorem third :
    interchangeable music (state (sharing true)) recital none ∧
    accepts music (state (sharing true)) (.has 0 none) ∧
    accepts music (state (sharing false)) (.deny (.has 0 none)) ∧
    ¬ accepts music (state fresh) (.has 0 none) ∧
    ¬ accepts music (state fresh) (.deny (.has 0 none)) ∧
    informative (state fresh) recital none := by
  refine ⟨(linked _ ⟨_,(open_file true).1⟩ _ _).mpr (.link rfl),
    (positive _ ⟨_,(open_file true).1⟩ _).mpr ⟨recital,rfl,.link rfl⟩,?_,?_,?_,?_⟩
  · intro f h
    change ¬(f none).1 = true
    rw [h.1 none office rfl,h.2.2 office rfl]
    decide
  · intro h
    cases (show false = true from h _ (open_file false).2)
  · exact fun h => h _ (open_file true).2 rfl
  · exact ⟨fun _ h => h.1,fun h => by
      cases (show true = false from congrArg Prod.fst (h _ (open_file false).2).2)⟩

def bothYes : Record Bool := ⟨Eq,fun _ => True,fun _ => False⟩
def binary : State Bool Bool := fun f => ∀ i, f i = true
theorem duplicate :
    accepts music (state bothYes) (.has 0 true) ∧
    accepts music (state bothYes) (.has 0 false) ∧
    informative (state bothYes) true false ∧
    binary (fun _ => true) ∧
    interchangeable (fun _ b => b = true) binary true false := by
  have e : state bothYes (fun i => (true,i)) := by
    refine ⟨?_,fun _ _ => rfl,fun _ h => False.elim h⟩
    intro i j h
    change i = j at h
    rw [h]
  exact ⟨fun _ h => h.2.1 _ trivial,fun _ h => h.2.1 _ trivial,
    ⟨fun _ h => h.1,fun h => by cases (h _ e).2⟩,fun _ => rfl,
    (substitution _ _ _ _).mpr (fun _ h => (h true).trans (h false).symm)⟩

def pos (x : Token) : Content Token := .has 0 x
theorem direct_reading (b : Bool) :
    direct music publicName (state (sharing b))
      (render publicName (.both (pos recital) (.deny (pos recital)))) ∧
    (∀ i, ¬accepts music (state (sharing b)) (.both (pos i) (.deny (pos i)))) ∧
    (∀ c, direct music publicName (state (sharing b)) (render publicName (fill c recital)) ↔
      direct music publicName (state (sharing b)) (render publicName (fill c office))) := by
  refine ⟨⟨.both (pos recital) (.deny (pos office)),rfl,?_⟩,?_,
    direct_substitution _ _ _ rfl⟩
  · intro f h
    refine ⟨h.2.1 recital rfl,?_⟩
    change ¬(f office).1 = true
    rw [h.2.2 office rfl]
    decide
  · intro i h
    have e := h _ (open_file b).1
    exact e.2 e.1
end Exchange

end Philosophy.Arguments.InformativeIdentity
end
