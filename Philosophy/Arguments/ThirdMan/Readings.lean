module

public import Philosophy.Arguments.ThirdMan.Reconstruction

/-!
# Plato — The Third Man regress

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ThirdMan

/-!
## Alternative premises

Can transmission among Forms alone preserve both original examples throughout the regress?
-/

namespace Alternatives
open Reconstruction
variable {X : Type}
def formTrans (m : Theory X) :=
  ∀ x y z, m.form x → m.form y → m.form z →
    m.partakes x y → m.partakes y z → m.partakes x z

def alternates : Theory Nat :=
  ⟨fun _ => True, fun y => 2 ≤ y, fun x y => 2 ≤ y ∧ x < y ∧
    (2 ≤ x ∨ y = 2 ∨ y % 2 = x)⟩

theorem control : Pairs alternates ∧ NonIdentity alternates ∧
    SelfPredication alternates ∧ formTrans alternates ∧
    ¬ Transitive alternates := by
  refine ⟨?_, fun x _ h => Nat.lt_irrefl x h.2.1, fun _ _ => trivial, ?_, ?_⟩
  · intro x y _ _ _
    by_cases a : 2 ≤ x
    · refine ⟨2*(x+y+1)+y, ?_⟩
      simp [alternates]; omega
    by_cases b : 2 ≤ y
    · refine ⟨2*(x+y+1)+x, ?_⟩
      simp [alternates]; omega
    exact ⟨2, by simp [alternates]; omega⟩
  · exact fun _ _ _ fx _ fz u v =>
      ⟨fz, Nat.lt_trans u.2.1 v.2.1, Or.inl fx⟩
  · intro tr
    have fail := tr 0 2 3 (by simp [alternates]) (by simp [alternates])
    simp [alternates] at fail

theorem loses_pair :
    Tower alternates (fun n => n + 2) ∧
    ¬ ∃ t, Tower alternates t ∧ ∀ n, alternates.partakes 0 (t n) ∧
      alternates.partakes 1 (t n) := by
  refine ⟨?_, ?_⟩
  · unfold Tower
    simp [alternates]
  · rintro ⟨t, tower, both⟩
    have eq (i : Nat) : t i = 2 := by
      have h := both i
      simp [alternates] at h
      omega
    exact Nat.zero_ne_one (tower.2.2 0 1 ((eq 0).trans (eq 1).symm))

/-- The local extra rule only carries the second member through a Form
    already shared by both members to a new Form shared with the first. -/
def carry (m : Theory X) (a b : X) :=
  ∀ f g, m.form f → m.form g → m.partakes a f → m.partakes b f →
    m.partakes a g → m.partakes f g → m.partakes b g

theorem restored (m : Theory X) (a b : X) (ha : m.large a) (hb : m.large b)
    (ne : a ≠ b) (pairs : Pairs m) (sp : SelfPredication m)
    (ni : NonIdentity m) (tr : formTrans m) (keep : carry m a b) :
    ∃ t, Tower m t ∧ ∀ n, m.partakes a (t n) ∧ m.partakes b (t n) := by
  let S := {f : X // m.form f ∧ m.partakes a f ∧ m.partakes b f}
  obtain ⟨u, hu⟩ := pairs a b ha hb ne
  have step (f : S) : ∃ g : S, m.partakes f.val g.val := by
    have diff : a ≠ f.val := fun eq => ni _ f.property.1 (eq ▸ f.property.2.1)
    obtain ⟨g, fg, ag, edge⟩ := pairs a f.val ha (sp _ f.property.1) diff
    exact ⟨⟨g, fg, ag, keep _ g f.property.1 fg f.property.2.1 f.property.2.2 ag edge⟩, edge⟩
  let chain : Nat → S := Nat.rec ⟨u, hu⟩ (fun _ f => Classical.choose (step f))
  let t (n : Nat) := (chain n).val
  have forms (n : Nat) : m.form (t n) := (chain n).property.1
  have next (n : Nat) : m.partakes (t n) (t (n+1)) := Classical.choose_spec (step (chain n))
  have links (i j : Nat) (lt : i < j) : m.partakes (t i) (t j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · exact eq.symm ▸ next i
      exact tr _ _ _ (forms i) (forms j) (forms (j+1)) (ih (by omega)) (next j)
  refine ⟨t, ⟨forms, links, ?_⟩, fun n => (chain n).property.2⟩
  intro i j eq
  have one : ¬ i < j := fun h => ni _ (forms j) (eq ▸ links i j h)
  have two : ¬ j < i := fun h => ni _ (forms i) (eq.symm ▸ links j i h)
  omega

end Alternatives

/-!
## Boundary case

Can resemblance restart the Third Man regress when a Form has largeness only by nature?
-/

namespace Boundary
open Reconstruction Reconstruction.Thing
variable {X : Type} (m : Theory X)
def like (x y : X) := m.partakes x y ∨ m.partakes y x
def common (r : X → X → Prop) :=
  ∀ x y, like m x y → ∃ g, m.form g ∧ r x g ∧ r y g

theorem challenge :
    (∀ x y, like twoModes x y → like twoModes y x) ∧
    UniqueForm twoModes ∧ ¬ SelfPredication twoModes ∧
    ¬ common twoModes twoModes.partakes := by
  refine ⟨fun _ _ => Or.symm, modes_model.2.2.2.1, modes_model.2.2.2.2.2, ?_⟩
  intro h
  obtain ⟨g,hg,_,p⟩ := h hill largeness (Or.inl ⟨by decide,rfl⟩)
  exact p.1 rfl

def wider (x y : Thing) := twoModes.partakes x y ∨ (byNature x ∧ x = y)
theorem reuse :
    common twoModes wider ∧ wider largeness largeness ∧
    ¬ twoModes.partakes largeness largeness ∧ ¬ twoModes.large largeness := by
  have all : ∀ x, wider x largeness := by
    intro x
    by_cases h : x = largeness
    · exact Or.inr ⟨h,h⟩
    · exact Or.inl ⟨h,rfl⟩
  exact ⟨fun x y _ => ⟨largeness,rfl,all x,all y⟩,all _,
    fun h => h.1 rfl,fun h => h rfl⟩

/-- Likeness of a particular to its paradigm drives the next survey.
    The order argument uses transmission among Forms only. -/
def transmit := ∀ f g h, m.form f → m.form g → m.form h →
    m.partakes f g → m.partakes g h → m.partakes f h

theorem ascent (survey : common m m.partakes) (ni : NonIdentity m)
    (tr : transmit m) (x f : X) (hf : m.form f) (start : m.partakes x f) :
    ∃ t, Tower m t ∧ t 0 = f ∧ ∀ n, m.partakes x (t n) := by
  let F := {g // m.form g ∧ m.partakes x g}
  have next (g : F) := survey x g.val (Or.inl g.property.2)
  let step (g : F) : F := ⟨Classical.choose (next g),
    (Classical.choose_spec (next g)).1,(Classical.choose_spec (next g)).2.1⟩
  let s : Nat → F := Nat.rec ⟨f,hf,start⟩ (fun _ g => step g)
  let t := fun n => (s n).val
  have applies (i : Nat) : m.form (t i) := (s i).property.1
  have succ (i : Nat) : m.partakes (t i) (t (i+1)) :=
    (Classical.choose_spec (next (s i))).2.2
  have later (i j : Nat) (lt : i < j) : m.partakes (t i) (t j) := by
    induction j with
    | zero => omega
    | succ n ih =>
      by_cases e : i = n
      · subst i; exact succ n
      · exact tr _ _ _ (applies i) (applies n) (applies (n+1)) (ih (by omega)) (succ n)
  have diff (i j : Nat) (lt : i < j) (eq : t i = t j) : False :=
    ni _ (applies j) (eq ▸ later i j lt)
  refine ⟨t,⟨applies,later,?_⟩,rfl,fun n => (s n).property.2⟩
  intro i j h
  have l : ¬ i < j := fun e => diff i j e h
  have r : ¬ j < i := fun e => diff j i e h.symm
  omega

def model : Theory Nat := { levels with large := fun n => n < 2 }
theorem live :
    ¬ SelfPredication model ∧ common model model.partakes ∧
    ∃ t, Tower model t ∧ t 0 = 2 ∧ ∀ n, model.partakes 0 (t n) := by
  have c : common model model.partakes := by
    intro x y _
    exact ⟨x+y+2,by simp [model, levels] <;> omega⟩
  refine ⟨fun sp => Nat.lt_irrefl 2 (sp 2 (Nat.le_refl _)), c,
    ascent model c hierarchy_model.2.2.2.1 ?_ 0 2 (Nat.le_refl _) ⟨Nat.le_refl _, by decide⟩⟩
  exact fun x y z _ _ _ => hierarchy_model.2.2.2.2 x y z

theorem cycle : common triangle triangle.partakes ∧ NonIdentity triangle ∧
    ¬ transmit triangle := by
  refine ⟨?_,pair_failure.2.2.2.1,?_⟩
  · intro x y h
    exact pair_failure.2.1 x y trivial trivial (h.elim id Ne.symm)
  · intro tr
    exact tr hill tower hill trivial trivial trivial (show hill ≠ tower by decide) (show tower ≠ hill by decide) rfl
theorem no_tower : ¬ ∃ t, Tower triangle t := by
  rintro ⟨t,_,_,inj⟩
  have repeat4 (a b c d : Thing) : a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rcases repeat4 (t 0) (t 1) (t 2) (t 3) with h|h|h|h|h|h
  all_goals have := inj _ _ h; omega
end Boundary

/-!
## Related arguments

Does the argument for one Bed stop the repeated survey of large things?
-/

namespace Exchange

open Reconstruction
variable {X : Type} (m : Theory X)

def Primary (x : X) :=
  m.form x ∧ ∀ y, m.form y → m.partakes x y → x = y

def PairOver (p q : X → Prop) :=
  ∀ x y, p x → q y → x ≠ y →
    ∃ z, m.form z ∧ m.partakes x z ∧ m.partakes y z

def BedRule := PairOver m (Primary m) (Primary m)
def Full := ∀ x, m.form x → Primary m x

theorem third_bed (b : BedRule m) : ∀ x y, Primary m x → Primary m y → x = y := by
  intro x y hx hy
  by_cases d : x = y
  · exact d
  obtain ⟨z,hz,h,k⟩ := b x y hx hy d
  exact (hx.2 z hz h).trans (hy.2 z hz k).symm

-- Two eligible objects have two unranked explanations.
def twins : Theory (Bool × Bool) :=
  ⟨fun x => x.1 = false, fun x => x.1 = true,
   fun x y => x.1 = false ∧ y.1 = true⟩

theorem no_rule : Plural twins.large ∧ UnrestrictedOM twins ∧ NonIdentity twins ∧
    Full twins ∧ Plural (Primary twins) ∧ ¬ BedRule twins := by
  have all : Full twins := fun x f => ⟨f,fun _ _ e => by
    have : true = false := Eq.trans (Eq.symm f) e.1
    contradiction⟩
  have two : Plural (Primary twins) :=
    ⟨(true,false),(true,true),all _ rfl,all _ rfl,by decide⟩
  refine ⟨⟨(false,false),(false,true),rfl,rfl,by decide⟩,
    fun _ _ l => ⟨(true,false),rfl,fun x h => ⟨l x h,rfl⟩⟩,
    fun _ f e => Bool.noConfusion (Eq.trans (Eq.symm f) e.1),all,two,?_⟩
  obtain ⟨x,y,h,k,d⟩ := two
  exact fun b => d (third_bed twins b x y h k)

theorem collision (seed : Plural m.large) (om : FiniteOM m)
    (sp : SelfPredication m) (ni : NonIdentity m) :
    (∃ t, Tower m t) ∧ ¬ (BedRule m ∧ Full m) := by
  obtain ⟨a,b,ha,hb,d⟩ := seed
  obtain ⟨t,ht,_⟩ := regress m a b ha hb d om sp ni
  exact ⟨⟨t,ht⟩,fun h => no_uniqueness m ⟨a,b,ha,hb,d⟩ om sp ni
    (fun x y f g => third_bed m h.1 x y (h.2 x f) (h.2 y g))⟩

theorem no_primary (seed : Plural m.large) (om : FiniteOM m)
    (sp : SelfPredication m) (ni : NonIdentity m) : ¬ ∃ p, Primary m p := by
  obtain ⟨a,b,ha,hb,d⟩ := seed
  rintro ⟨p,f,h⟩
  obtain ⟨z,hz,n,_,_,e⟩ := fresh m a b ha hb d om sp ni [p] (by simp [f])
  exact n (List.mem_singleton.mpr (h z hz (e p (by simp))).symm)

theorem empty_victory : BedRule levels ∧ ¬ ∃ p, Primary levels p := by
  obtain ⟨s,o,h,n,_⟩ := hierarchy_model
  have g := no_primary levels s o h n
  exact ⟨fun x _ hx => False.elim (g ⟨x,hx⟩),g⟩

def Mixed := PairOver m (Primary m) m.form

theorem mixed_cost (ni : NonIdentity m) (p : ∃ x, Primary m x) :
    Mixed m ↔ UniqueForm m := by
  obtain ⟨x,hx⟩ := p
  constructor
  · intro h
    have one (y : X) (f : m.form y) : x = y := by
      by_cases e : x = y
      · exact e
      obtain ⟨z,hz,a,_⟩ := h x y hx f e
      have w := hx.2 z hz a
      subst z
      exact False.elim (ni x hx.1 a)
    exact fun y z f g => (one y f).symm.trans (one z g)
  · exact fun u x y p q ne => False.elim (ne (u x y p.1 q))

theorem single : Plural twoModes.large ∧ UnrestrictedOM twoModes ∧ NonIdentity twoModes ∧
    Full twoModes ∧ (∃ x, Primary twoModes x) ∧ Mixed twoModes ∧
    ¬ SelfPredication twoModes ∧ ¬ ∃ t, Tower twoModes t := by
  obtain ⟨s,o,n,u,_,b⟩ := modes_model
  have a : Full twoModes := fun x h => ⟨h,fun y k _ => u x y h k⟩
  have p : ∃ x, Primary twoModes x := ⟨Thing.largeness,a _ rfl⟩
  refine ⟨s,o,n,a,p,(mixed_cost _ n p).mpr u,b,?_⟩
  rintro ⟨t,h⟩
  exact Nat.zero_ne_one (h.2.2 0 1 (u _ _ (h.1 0) (h.1 1)))

def localTheory : Theory X :=
  ⟨m.large, fun x => m.form x ∧ m.large x, m.partakes⟩

theorem local_ascent (a b : X) (ha : m.large a) (hb : m.large b) (d : a ≠ b)
    (om : FiniteOM (localTheory m)) (ni : NonIdentity m) :
    ∃ t, Tower m t ∧ ∀ n, m.partakes a (t n) ∧ m.partakes b (t n) := by
  obtain ⟨t,h,k⟩ := regress (localTheory m) a b ha hb d om
    (fun _ f => f.2) (fun x f => ni x f.1)
  exact ⟨t,⟨fun i => (h.1 i).1,h.2⟩,k⟩

def capped : Theory (Option Nat) :=
  ⟨fun x => x ≠ none, fun x => match x with
    | none => True
    | some j => 2 ≤ j,
   fun x y => match x,y with
    | none,_ => False
    | some _,none => True
    | some i,some j => 2 ≤ j ∧ i < j⟩

theorem below : FiniteOM (localTheory capped) := by
  intro xs _ all
  refine ⟨some ((xs.map (fun x => x.getD 0)).sum + 2),⟨Nat.le_add_left 2 _,by intro e; contradiction⟩,?_⟩
  intro x h
  have l := all _ h
  cases x with
  | none => exact False.elim (l rfl)
  | some i =>
    change 2 ≤ _ ∧ i < _
    have aux : ∀ ys : List (Option Nat), some i ∈ ys → i ≤ (ys.map (fun z => z.getD 0)).sum := by
      intro ys mem
      induction ys with
      | nil => contradiction
      | cons y ys ih =>
        simp only [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp mem with e|t
        · subst y
          exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih t) (Nat.le_add_left _ _)
    have l' := aux xs h
    exact ⟨Nat.le_add_left 2 _,by omega⟩

theorem compatible :
    Plural capped.large ∧ UnrestrictedOM capped ∧ NonIdentity capped ∧
    BedRule capped ∧ Primary capped none ∧ (∀ x, capped.large x → capped.partakes x none) ∧
    ¬ SelfPredication capped ∧ ¬ Mixed capped ∧
    (∃ t, Tower capped t ∧ ∀ n, capped.partakes (some 0) (t n) ∧
      capped.partakes (some 1) (t n)) := by
  have n : NonIdentity capped := by
    rintro (_|i) _ h
    · exact h
    · exact Nat.lt_irrefl i h.2
  have p : Primary capped none := ⟨True.intro,fun _ _ h => False.elim h⟩
  have ub : ∀ x, capped.large x → capped.partakes x none := by
    rintro (_|i) l
    · exact False.elim (l rfl)
    · trivial
  have only (x) (q : Primary capped x) : x = none := by
    by_cases h : x = none
    · exact h
    · exact q.2 _ p.1 (ub _ h)
  have a : capped.large (some 0) := fun h => by contradiction
  have b : capped.large (some 1) := fun h => by contradiction
  refine ⟨⟨_,_,a,b,by decide⟩,fun _ _ l => ⟨none,p.1,fun x h => ub _ (l x h)⟩,n,
    fun x y f g d => False.elim (d ((only x f).trans (only y g).symm)),
    p,ub,fun sp => sp _ p.1 rfl,?_,local_ascent _ _ _ a b (by decide) below n⟩
  intro h
  have e := (mixed_cost _ n ⟨_,p⟩).mp h none (some 2) p.1 (Nat.le_refl _)
  contradiction

end Exchange

end Philosophy.Arguments.ThirdMan
end
