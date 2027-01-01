module

public import Philosophy.Arguments.Incommensurability.Reconstruction

/-!
# Kuhn — Scientific incommensurability

Does the offered rendering preserve this historical grouping, or secure the more limited
identification where specified?
-/

@[expose] public section
namespace Philosophy.Arguments.Incommensurability

namespace Comparison
open Reconstruction

variable {A B X : Type}
def Applied (src : X → A) (tgt : X → B) (f : A → B) (xs : List X) :=
  ∀ a x, x ∈ xs → (src x = a ↔ tgt x = f a)

def Similarity (src : A → A → Bool) (tgt : B → B → Bool) (f : A → B) :=
  ∀ a b, src a b = tgt (f a) (f b)

def terms (label : X → A) (xs : List X) : Lexicon A {x // x ∈ xs} :=
  fun a x => label x.val = a

theorem reports (src : X → A) (tgt : X → B) (f : A → B) (xs : List X) :
    Applied src tgt f xs ↔
      Faithful (terms src xs) (terms tgt xs) (fun a => .atom (f a)) := by
  constructor
  · intro h
    apply compositional
    exact fun a x => h a x.val x.property
  · intro h a x hx
    exact h (.atom a) ⟨x,hx⟩

theorem structure_of (src : X → A) (tgt : X → B) (f : A → B) (xs : List X)
    (occurs : ∀ a, ∃ x ∈ xs, src x = a) :
    Applied src tgt f xs ↔
      (∀ x ∈ xs, tgt x = f (src x)) ∧ Function.Injective f := by
  constructor
  · intro h
    refine ⟨fun x hx => (h _ x hx).mp rfl,?_⟩
    intro a b eq
    obtain ⟨x,hx,rfl⟩ := occurs a
    exact (h b x hx).mpr (((h _ x hx).mp rfl).trans eq)
  · rintro ⟨h,i⟩ a x hx
    rw [h x hx]
    exact ⟨congrArg f,fun h => i h⟩

theorem blocks (src : X → A) (tgt : X → B) (xs : List X)
    (x y : X) (hx : x ∈ xs) (hy : y ∈ xs) (e : src x = src y)
    (diff : tgt x ≠ tgt y) : ¬ ∃ f, Applied src tgt f xs := by
  rintro ⟨f,h⟩
  exact diff (((h _ x hx).mp e).trans ((h _ y hy).mp rfl).symm)

inductive Group where | K | N | D deriving DecidableEq
inductive Sample where | one | two | near | far | strange deriving DecidableEq
inductive Category where | shared | apart | neighbor | contrast deriving DecidableEq
inductive Word where | alpha | beta | gamma | delta deriving DecidableEq
open Group Sample Category Word
def oldClass : Sample → Group
  | near => N
  | far => D
  | _ => K
def regular : Group → Category
  | K => shared
  | N => neighbor
  | D => contrast
def allKinds := [K,N,D]
def actual := [one,two,near,far]
def wider := strange :: actual
def normal (x : Sample) := regular (oldClass x)
def vocabulary : Sample → Word
  | near => gamma
  | far => delta
  | _ => alpha
def secondWord (x : Sample) := if x = two then beta else vocabulary x
def names : Word → Category
  | gamma => neighbor
  | delta => contrast
  | _ => shared
def separate (w : Word) := if w = beta then apart else names w
def usual (a b : Category) :=
  a == b || (a == shared && b == neighbor) || (b == shared && a == neighbor)
def original (a b : Group) := usual (regular a) (regular b)

structure Manual where
  utter : Sample → Word := vocabulary
  means : Word → Category := names
  classify : Sample → Category := normal
  link : Category → Category → Bool := usual
  method : Sample → Nat := fun _ => 0

def refers (m : Manual) (x : Sample) := m.means (m.utter x) == m.classify x
def localOnly (m : Manual) (xs : List Sample) := xs.all (refers m)
def renders (m : Manual) (xs : List Sample) :=
  xs.all fun x => m.means (m.utter x) == regular (oldClass x)
def matchesAt (m : Manual) (xs : List Sample) :=
  localOnly m xs && renders m xs &&
    allKinds.all fun a => allKinds.all fun b => original a b == m.link (regular a) (regular b)

theorem corresponds (m : Manual) (xs : List Sample) :
    matchesAt m xs = true ↔
      (∀ x ∈ xs, m.means (m.utter x) = regular (oldClass x)) ∧
      Applied oldClass m.classify regular xs ∧ Similarity original m.link regular := by
  have inj : Function.Injective regular := by
    intro a b; cases a <;> cases b <;> simp [regular]
  have cover : ∀ a, a ∈ allKinds := by intro a; cases a <;> simp [allKinds]
  simp only [matchesAt,localOnly,refers,renders,List.all_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨h,g⟩,l⟩
    refine ⟨g,?_,fun a b => l a (cover a) b (cover b)⟩
    intro a x hx
    rw [← h x hx,g x hx]
    exact ⟨congrArg regular,fun h => inj h⟩
  · rintro ⟨g,h,l⟩
    exact ⟨⟨fun x hx => (g x hx).trans ((h _ x hx).mp rfl).symm,g⟩,fun a _ b _ => l a b⟩

def idiom : Manual := {}
def criteria : Manual := {method := fun _ => 1}
def synonyms : Manual := {utter := secondWord}
def divided : Manual :=
  {utter := secondWord,means := separate,classify := fun x => separate (secondWord x)}
def missing : Manual := {link := fun a b => a == b}
def extra : Manual := {link := fun a b => usual a b ||
  (a == shared && b == contrast) || (b == shared && a == contrast)}
def surprise : Manual := {classify := fun x => if x = strange then contrast else normal x}

theorem identity :
    (localOnly idiom actual = true ∧ matchesAt idiom actual = true ∧ matchesAt idiom wider = true) ∧
    (localOnly criteria actual = true ∧ matchesAt criteria actual = true ∧ matchesAt criteria wider = true) ∧
    (localOnly synonyms actual = true ∧ matchesAt synonyms actual = true ∧ matchesAt synonyms wider = true) ∧
    (localOnly divided actual = true ∧ matchesAt divided actual = false ∧ matchesAt divided wider = false) ∧
    criteria.method one ≠ idiom.method one ∧ synonyms.utter one ≠ synonyms.utter two := by decide

theorem comparing :
    (localOnly missing actual = true ∧ matchesAt missing actual = false ∧ matchesAt missing wider = false) ∧
    (localOnly extra actual = true ∧ matchesAt extra actual = false ∧ matchesAt extra wider = false) ∧
    (localOnly surprise actual = true ∧ matchesAt surprise actual = true ∧ matchesAt surprise wider = false) ∧
    localOnly surprise wider = false := by decide

theorem kirwan :
    refers divided one = true ∧ localOnly divided [one,two] = true ∧
    matchesAt divided actual = false ∧ matchesAt divided wider = false ∧
    ¬ ∃ f, Applied oldClass divided.classify f [one,two] := by
  exact ⟨rfl,rfl,rfl,rfl,blocks _ _ _ one two (by simp) (by simp) rfl (by decide)⟩

theorem criteria_free (m : Manual) (g : Sample → Nat) (xs : List Sample) :
    matchesAt {m with method := g} xs = matchesAt m xs := rfl

theorem grows (m : Manual) (xs : List Sample) (x : Sample) :
    matchesAt m (x :: xs) = true ↔ matchesAt m xs = true ∧
      m.means (m.utter x) = regular (oldClass x) ∧ m.classify x = regular (oldClass x) := by
  simp [matchesAt,renders,localOnly,refers]
  grind

def eligible (m : Manual) (xs : List Sample) (f : Group → Category) :=
  (∀ x ∈ xs, m.means (m.utter x) = f (oldClass x)) ∧
  Applied oldClass m.classify f xs ∧ Similarity original m.link f

def interprets (m : Manual) (xs : List Sample) := ∃ f, eligible m xs f

def choose (m : Manual) (rep : Group → Sample) (a : Group) := m.classify (rep a)
theorem forced (m : Manual) (xs : List Sample) (f : Group → Category)
    (rep : Group → Sample) (ok : ∀ a, rep a ∈ xs ∧ oldClass (rep a) = a)
    (h : eligible m xs f) : f = choose m rep := by
  funext a
  exact ((h.2.1 a (rep a) (ok a).1).mp (ok a).2).symm

def rep : Group → Sample
  | K => one
  | N => near
  | D => far
def anchored (m : Manual) := ∀ a, m.classify (rep a) = regular a

theorem recovers (m : Manual) (xs : List Sample) (ok : ∀ a, rep a ∈ xs)
    (anchor : anchored m) : interprets m xs ↔ matchesAt m xs = true := by
  rw [corresponds]
  constructor
  · rintro ⟨f,h⟩
    have e := forced m xs f rep (fun a => ⟨ok a,by cases a <;> rfl⟩) h
    have same : choose m rep = regular := funext anchor
    rw [same] at e
    subst f
    exact h
  · exact fun h => ⟨regular,h⟩

theorem fixed_cases (m : Manual)
    (h : m = idiom ∨ m = criteria ∨ m = synonyms ∨ m = divided ∨
      m = missing ∨ m = extra ∨ m = surprise) :
    (interprets m actual ↔ matchesAt m actual = true) ∧
    (interprets m wider ↔ matchesAt m wider = true) := by
  have ok : anchored m := by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro a <;> cases a <;> rfl
  exact ⟨recovers _ _ (fun a => by cases a <;> simp [rep,actual]) ok,
    recovers _ _ (fun a => by cases a <;> simp [rep,actual,wider]) ok⟩

def perm : Category → Category
  | neighbor => shared
  | shared => neighbor
  | x => x

def renamed : Manual :=
  {means := perm ∘ names, classify := perm ∘ normal,
    link := fun a b => usual (perm a) (perm b)}

theorem permutation :
    matchesAt renamed actual = false ∧ interprets renamed actual ∧
    ¬ interprets divided actual ∧ ¬ interprets missing actual := by
  refine ⟨rfl,⟨perm ∘ regular,?_,?_,?_⟩,?_,?_⟩
  · intro x _; cases x <;> rfl
  · intro a x _; cases a <;> cases x <;> decide
  · intro a b; cases a <;> cases b <;> rfl
  · intro h
    exact Bool.noConfusion ((fixed_cases _ (.inr (.inr (.inr (.inl rfl))))).1.mp h)
  · intro h
    exact Bool.noConfusion ((fixed_cases _ (.inr (.inr (.inr (.inr (.inl rfl)))))).1.mp h)

def ambiguous : Manual :=
  {link := fun a b => usual a b || (a == apart && b == shared) || (a == shared && b == apart)}
def alternate (a : Group) := if a = N then apart else regular a
theorem without_n :
    regular ≠ alternate ∧
    eligible ambiguous [one,two,far] regular ∧
    eligible ambiguous [one,two,far] alternate ∧
    ¬ eligible ambiguous actual alternate := by
  refine ⟨fun e => Category.noConfusion (congrFun e N),⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x _; cases x <;> rfl
  · intro a x _; cases a <;> cases x <;> decide
  · intro a b; cases a <;> cases b <;> rfl
  · intro x h; simp at h; rcases h with rfl|rfl|rfl <;> rfl
  · intro a x h; simp at h; rcases h with rfl|rfl|rfl <;> cases a <;> decide
  · intro a b; cases a <;> cases b <;> rfl
  · exact fun h => Category.noConfusion (h.1 near (by simp [actual]))

-- Two observable marks and two classification procedures.
def markings (x : Sample) : Bool × Bool :=
  match x with
  | near => (true,false)
  | far => (true,true)
  | _ => (false,x == strange)

def ruleA (u : Bool × Bool) :=
  if !u.1 then shared else if u.2 then contrast else neighbor
def ruleB (u : Bool × Bool) :=
  if u.2 then contrast else if u.1 then neighbor else shared
def diagnostic (rule : Bool × Bool → Category) : Manual :=
  {classify := rule ∘ markings}

theorem procedures :
    (∀ x ∈ actual, ruleA (markings x) = ruleB (markings x)) ∧
    ruleA (markings strange) ≠ ruleB (markings strange) ∧
    matchesAt (diagnostic ruleA) actual = true ∧ matchesAt (diagnostic ruleB) actual = true ∧
    matchesAt (diagnostic ruleA) wider = true ∧ matchesAt (diagnostic ruleB) wider = false := by
  refine ⟨?_,by decide⟩
  intro x h
  simp [actual] at h; rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem all_checks :
    interprets idiom actual ∧ interprets criteria actual ∧ ¬ interprets divided actual ∧
    interprets synonyms actual ∧ ¬ interprets missing actual ∧ ¬ interprets extra actual ∧
    interprets surprise actual ∧ ¬ interprets surprise wider ∧
    refers divided one = true ∧ ¬ interprets divided [one,two] := by
  refine ⟨?_,?_,permutation.2.2.1,?_,permutation.2.2.2,?_,?_,?_,rfl,?_⟩
  · exact (fixed_cases _ (.inl rfl)).1.mpr rfl
  · exact (fixed_cases _ (.inr (.inl rfl))).1.mpr rfl
  · exact (fixed_cases _ (.inr (.inr (.inl rfl)))).1.mpr rfl
  · exact fun h => Bool.noConfusion
      ((fixed_cases _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))).1.mp h)
  · exact (fixed_cases _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))).1.mpr rfl
  · exact fun h => Bool.noConfusion
      ((fixed_cases _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))).2.mp h)
  · exact fun ⟨f,h⟩ => kirwan.2.2.2.2 ⟨f,h.2.1⟩

end Comparison

end Philosophy.Arguments.Incommensurability
end
