module

public import Std

/-!
# Plato — The Third Man regress

Does the Form of Largeness belong in the same group as the things whose size it explains?
-/

@[expose] public section
namespace Philosophy.Arguments.ThirdMan

namespace Reconstruction

/-- Fix one predicate, largeness. Forms and sensible things can occur in
the same survey. Participation is directed from participant to form. -/
structure Theory (X : Type) where
  large : X → Prop
  form : X → Prop
  partakes : X → X → Prop

variable {X : Type} (m : Theory X)

def Plural (p : X → Prop) := ∃ x y, p x ∧ p y ∧ x ≠ y

def Over (p : X → Prop) := ∃ f, m.form f ∧ ∀ x, p x → m.partakes x f

def FiniteOM :=
  ∀ xs : List X, Plural (fun x => x ∈ xs) → (∀ x ∈ xs, m.large x) →
    Over m (fun x => x ∈ xs)

def UnrestrictedOM :=
  ∀ p, Plural p → (∀ x, p x → m.large x) → Over m p

def SelfPredication := ∀ f, m.form f → m.large f
def NonIdentity := ∀ f, m.form f → ¬ m.partakes f f
def UniqueForm := ∀ f g, m.form f → m.form g → f = g

/-- Survey all the original items together with any finite collection
of previously proposed forms. No choice of a whole sequence is needed. -/
theorem fresh (a b : X) (ha : m.large a) (hb : m.large b) (ne : a ≠ b)
    (om : FiniteOM m)
    (sp : SelfPredication m) (ni : NonIdentity m)
    (prior : List X) (good : ∀ f ∈ prior, m.form f) :
    ∃ g, m.form g ∧ g ∉ prior ∧ m.partakes a g ∧ m.partakes b g ∧
      ∀ f ∈ prior, m.partakes f g := by
  have many : Plural (fun x => x ∈ a :: b :: prior) := ⟨a,b,by simp,by simp,ne⟩
  have large : ∀ x ∈ a :: b :: prior, m.large x := by
    intro x h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | mem
    · exact ha
    · exact hb
    · exact sp x (good x mem)
  obtain ⟨g, hg, above⟩ := om _ many large
  have members (x : X) (hx : x ∈ prior) := above x (by simp [hx])
  exact ⟨g, hg, fun h => ni g hg (members g h), above a (by simp), above b (by simp), members⟩

theorem no_uniqueness (seed : Plural m.large) (om : FiniteOM m)
    (sp : SelfPredication m) (ni : NonIdentity m) : ¬ UniqueForm m := by
  intro one
  obtain ⟨a,b,ha,hb,ne⟩ := seed
  obtain ⟨f,hf,_⟩ := fresh m a b ha hb ne om sp ni [] (by simp)
  obtain ⟨g,hg,other,_⟩ := fresh m a b ha hb ne om sp ni [f] (by simp [hf])
  exact other (List.mem_singleton.mpr (one g f hg hf))

/-- Each earlier form participates in *every* later one. -/
def Tower (t : Nat → X) :=
  (∀ n, m.form (t n)) ∧ (∀ i j, i < j → m.partakes (t i) (t j)) ∧
    (∀ i j, t i = t j → i = j)

theorem regress (a b : X) (ha : m.large a) (hb : m.large b) (ne : a ≠ b)
    (om : FiniteOM m) (sp : SelfPredication m) (ni : NonIdentity m) :
    ∃ t, Tower m t ∧ ∀ n, m.partakes a (t n) ∧ m.partakes b (t n) := by
  let Batch := {xs : List X // ∀ f ∈ xs, m.form f}
  have step (c : Batch) := fresh m a b ha hb ne om sp ni c.val c.property
  let new (b : Batch) := Classical.choose (step b)
  have spec (c : Batch) : m.form (new c) ∧ new c ∉ c.val ∧
      m.partakes a (new c) ∧ m.partakes b (new c) ∧
      ∀ f ∈ c.val, m.partakes f (new c) := Classical.choose_spec (step c)
  let add (b : Batch) : Batch := ⟨new b :: b.val, by
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact (spec b).1
    · exact b.property _ h⟩
  let history : Nat → Batch := Nat.rec ⟨[],by simp⟩ (fun _ b => add b)
  let t (i : Nat) := new (history i)
  have entry (i j : Nat) (lt : i < j) : t i ∈ (history j).val := by
    induction j with
    | zero => omega
    | succ k ih =>
      change t i ∈ t k :: (history k).val
      by_cases eq : i = k
      · exact List.mem_cons.mpr (Or.inl (congrArg t eq))
      · exact List.mem_cons.mpr (Or.inr (ih (by omega)))
  have diff (i j : Nat) (lt : i < j) (e : t i = t j) : False :=
    (spec (history j)).2.1 (show t j ∈ (history j).val from e ▸ entry i j lt)
  refine ⟨t, ⟨fun i => (spec (history i)).1,
      fun i j lt => (spec (history j)).2.2.2.2 _ (entry i j lt), ?_⟩,
      fun n => ⟨(spec (history n)).2.2.1, (spec (history n)).2.2.2.1⟩⟩
  intro i j e
  have h : ¬ i < j := fun lt => diff i j lt e
  have h' : ¬ j < i := fun lt => diff j i lt e.symm
  omega

/-- If all large things may be surveyed at once, even an infinite
hierarchy cannot supply an external form. -/
theorem all_at_once (seed : Plural m.large) (om : UnrestrictedOM m)
    (sp : SelfPredication m) (ni : NonIdentity m) : False := by
  obtain ⟨g,hg,h⟩ := om m.large seed (fun _ x => x)
  exact ni g hg (h _ (sp _ hg))

/-- A further interpretation assigns a constituent of f to its
participation in g. Distinct upper forms must give distinct constituents. -/
def DistinctShares {Y : Type} (share : X → X → Y) :=
  ∀ f g h, m.form f → m.form g → m.form h → m.partakes f g → m.partakes f h →
    share f g = share f h → g = h

theorem internal_multiplicity {Y : Type} (share : X → X → Y)
    (d : DistinctShares m share) (t : Nat → X) (h : Tower m t) (n : Nat) :
    ∀ i j, share (t n) (t (n+i+1)) = share (t n) (t (n+j+1)) → i = j := by
  intro i j eq
  have e := d _ _ _ (h.1 n) (h.1 (n+i+1)) (h.1 (n+j+1))
    (h.2.1 _ _ (by omega)) (h.2.1 _ _ (by omega)) eq
  have inj := h.2.2 _ _ e
  omega

/-- What is lost if only pairs are surveyed? -/
def Pairs :=
  ∀ a b, m.large a → m.large b → a ≠ b →
    ∃ f, m.form f ∧ m.partakes a f ∧ m.partakes b f

def Transitive := ∀ x y z, m.partakes x y → m.partakes y z → m.partakes x z

theorem pairs_iff (seed : Plural m.large) (sp : SelfPredication m)
    (tr : Transitive m) : Pairs m ↔ FiniteOM m := by
  constructor
  · intro pairs
    obtain ⟨a,b,ha,hb,ne⟩ := seed
    have lift (x : X) (hx : m.large x) : ∃ f, m.form f ∧ m.partakes x f := by
      by_cases e : x = a
      · subst x
        obtain ⟨f,hf,hx',_⟩ := pairs a b ha hb ne
        exact ⟨f,hf,hx'⟩
      · obtain ⟨f,hf,hx',_⟩ := pairs x a hx ha e
        exact ⟨f,hf,hx'⟩
    have aux (xs : List X) (all : ∀ x ∈ xs, m.large x) : Over m (fun x => x ∈ xs) := by
      induction xs with
      | nil =>
        obtain ⟨f,hf,_⟩ := lift a ha
        exact ⟨f, hf, by simp⟩
      | cons x xs ih =>
        obtain ⟨f,hf,part⟩ := ih (fun y hy => all y (by simp [hy]))
        have common : ∃ g, m.form g ∧ m.partakes x g ∧ m.partakes f g := by
          by_cases e : x = f
          · subst x
            obtain ⟨g,hg,hfg⟩ := lift f (sp _ hf)
            exact ⟨g,hg,hfg,hfg⟩
          · exact pairs x f (all x (by simp)) (sp _ hf) e
        obtain ⟨g,hg,hx,hfg⟩ := common
        refine ⟨g,hg,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx
        · exact tr y f g (part y h) hfg
    exact fun xs _ => aux xs
  · intro om a b ha hb ne
    have many : Plural (fun x => x ∈ [a,b]) := ⟨a,b,by simp,by simp,ne⟩
    obtain ⟨f,hf,h⟩ := om _ many (by simp [ha,hb])
    exact ⟨f,hf,h a (by simp),h b (by simp)⟩

def levels : Theory Nat :=
  ⟨fun _ => True, fun x => 2 ≤ x, fun x f => 2 ≤ f ∧ x < f⟩

theorem hierarchy_model : Plural levels.large ∧ FiniteOM levels ∧
    SelfPredication levels ∧ NonIdentity levels ∧ Transitive levels := by
  have seed : Plural levels.large := ⟨0,1,True.intro,True.intro,by decide⟩
  have sp : SelfPredication levels := fun _ _ => True.intro
  have tr : Transitive levels := fun _ _ _ h k => ⟨k.1,Nat.lt_trans h.2 k.2⟩
  refine ⟨seed, (pairs_iff levels seed sp tr).mp ?_, sp,
    fun f _ h => Nat.lt_irrefl f h.2, tr⟩
  intro x y _ _ _
  exact ⟨x+y+2, by simp [levels] <;> omega⟩

theorem shares_independent : (∃ t, Tower levels t) ∧
    DistinctShares levels (fun _ g => g) ∧
    ¬ DistinctShares levels (fun _ _ => ()) := by
  obtain ⟨_,om,sp,ni,_⟩ := hierarchy_model
  obtain ⟨t,ht,_⟩ := regress levels 0 1 True.intro True.intro (by decide) om sp ni
  refine ⟨⟨t,ht⟩, fun _ _ _ _ _ _ _ _ e => e, ?_⟩
  intro d
  have bad := internal_multiplicity levels _ d t ht 0 0 1 rfl
  contradiction

inductive Thing where | hill | tower | largeness
  deriving DecidableEq
open Thing

/-- Reading 'the large is large' as attribution of a nature. -/
def twoModes : Theory Thing :=
  ⟨fun x => x ≠ largeness, fun x => x = largeness,
   fun x f => x ≠ largeness ∧ f = largeness⟩
def byNature (x : Thing) := x = largeness

theorem modes_model : Plural twoModes.large ∧ UnrestrictedOM twoModes ∧
    NonIdentity twoModes ∧ UniqueForm twoModes ∧
    (∀ x, twoModes.form x → byNature x) ∧ ¬ SelfPredication twoModes := by
  exact ⟨⟨hill,tower,by simp [twoModes],by simp [twoModes],by decide⟩,
    fun _ _ all => ⟨largeness,rfl,fun x hx => ⟨all x hx,rfl⟩⟩,
    fun _ h g => g.1 h, fun _ _ h g => h.trans g.symm, fun _ h => h,
    fun sp => sp largeness rfl rfl⟩

def reflexive : Theory Thing :=
  ⟨fun _ => True, fun x => x = largeness, fun _ f => f = largeness⟩

theorem self_explanation : Plural reflexive.large ∧ UnrestrictedOM reflexive ∧
    SelfPredication reflexive ∧ UniqueForm reflexive ∧ ¬ NonIdentity reflexive := by
  exact ⟨⟨hill,tower,True.intro,True.intro,by decide⟩,
    fun _ _ _ => ⟨largeness,rfl,fun _ _ => rfl⟩,
    fun _ _ => True.intro, fun _ _ h g => h.trans g.symm, fun ni => ni _ rfl rfl⟩

/-- A common third object for any distinct pair. No common fourth. -/
def triangle : Theory Thing := ⟨fun _ => True, fun _ => True, fun x y => x ≠ y⟩

theorem pair_failure : Plural triangle.large ∧ Pairs triangle ∧
    SelfPredication triangle ∧ NonIdentity triangle ∧ ¬ FiniteOM triangle := by
  refine ⟨⟨hill,tower,True.intro,True.intro,by decide⟩, ?_,
    fun _ _ => True.intro, fun _ _ h => h rfl, ?_⟩
  · intro a b _ _ ne
    unfold triangle
    cases a <;> cases b <;> simp_all
    all_goals first | exact ⟨hill,by decide⟩ | exact ⟨tower,by decide⟩ |
      exact ⟨largeness,by decide⟩
  · intro om
    have many : Plural (fun x => x ∈ [hill,tower,largeness]) :=
      ⟨hill,tower,by simp,by simp,by decide⟩
    obtain ⟨g,_,h⟩ := om _ many (fun _ _ => True.intro)
    exact h g (by cases g <;> simp) rfl

end Reconstruction

end Philosophy.Arguments.ThirdMan
end
