module

public import Philosophy.Arguments.ThirdMan.Readings
public import Philosophy.Arguments.ThirdMan.Comparison

/-!
# Plato — The Third Man regress

A fixed referent across all the paired comparisons covers the plurality. Keep the domain of
participation separate from the property attributed to the explanatory Form.
-/

@[expose] public section
namespace Philosophy.Arguments.ThirdMan

namespace Revision
open Comparison

open Reconstruction
variable {X : Type} (s : Theory X) {a b : X}

def twins := ∀ x y, s.large x → s.large y → x ≠ y →
  ∃ f, s.form f ∧ s.partakes x f ∧ s.partakes y f
def inheritFrom := ∀ x y z, s.form y → s.form z →
  s.partakes x y → s.partakes y z → s.partakes x z

theorem combine (start : Seed s a b) (pairs : twins s) (self : SelfPredication s)
    (carry : inheritFrom s) : FiniteOM s := by
  have merge (x y : X) (hx : s.large x) (hy : s.large y) :
      ∃ f, s.form f ∧ s.partakes x f ∧ s.partakes y f := by
    by_cases same : x = y
    · subst y
      obtain ⟨z,hz,d⟩ : ∃ z, s.large z ∧ x ≠ z := by
        by_cases p : x = a
        · exact ⟨b,start.right,p ▸ start.diff⟩
        · exact ⟨a,start.left,p⟩
      obtain ⟨f,t,h,_⟩ := pairs x z hx hz d
      exact ⟨f,t,h,h⟩
    · exact pairs x y hx hy same
  have collect (xs : List X) (hl : ∀ x ∈ xs, s.large x) : Over s (fun x => x ∈ xs) := by
    induction xs with
    | nil =>
      obtain ⟨f,hf,_⟩ := start.answer
      exact ⟨f,hf,by simp⟩
    | cons x xs ih =>
      obtain ⟨g,hg,member⟩ := ih (fun t ht => hl t (by simp [ht]))
      obtain ⟨f,hf,p,q⟩ := merge x g (hl _ (by simp)) (self _ hg)
      refine ⟨f,hf,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact p
      · exact carry _ _ _ hg hf (member y h) q
  exact fun xs _ hl => collect xs hl

theorem ascent (start : Seed s a b) (pairs : twins s) (self : SelfPredication s)
    (carry : inheritFrom s) : goal s a b :=
  original start (combine s start pairs self carry) self

def three : Theory Nat := ⟨fun _ => True,fun f => 2 ≤ f ∧ f ≤ 4,
  fun x f => 2 ≤ f ∧ f ≤ 4 ∧ x ≠ f⟩
theorem control :
    Seed three 0 1 ∧ SelfPredication three ∧ twins three ∧ ¬ goal three 0 1 := by
  refine ⟨⟨trivial,trivial,by decide,⟨2,by simp [three]⟩,fun _ _ h => h.2.2 rfl⟩,
    fun _ _ => trivial,?_,?_⟩
  · intro x y _ _ _
    by_cases h : x ≠ 2 ∧ y ≠ 2
    · exact ⟨2,by simp [three,h]⟩
    by_cases k : x ≠ 3 ∧ y ≠ 3
    · exact ⟨3,by simp [three,k]⟩
    exact ⟨4,by simp [three]; omega⟩
  · rintro ⟨t,⟨f,_,inj⟩,_⟩
    have A := f 0; have B := f 1; have C := f 2; have D := f 3
    have p := inj 0 1; have q := inj 0 2; have r := inj 0 3
    have u := inj 1 2; have v := inj 1 3; have w := inj 2 3
    simp only [three] at A B C D
    omega

def sameAcross (p : X → Prop) :=
  ∃ f, s.form f ∧ ∀ x y, p x → p y → x ≠ y → s.partakes x f ∧ s.partakes y f
def answers (p : X → Prop) :=
  ∀ x y, p x → p y → x ≠ y → ∃ f, s.form f ∧ s.partakes x f ∧ s.partakes y f

theorem common (p : X → Prop) (many : Plural p) :
    sameAcross s p ↔ Over s p := by
  obtain ⟨u,v,h,k,d⟩ := many
  constructor
  · rintro ⟨f,t,e⟩
    refine ⟨f,t,?_⟩
    intro z hz
    by_cases q : z = u
    · subst z; exact (e u v h k d).1
    · exact (e z u hz h q).1
  · rintro ⟨f,t,hf⟩
    exact ⟨f,t,fun x y hx hy _ => ⟨hf x hx,hf y hy⟩⟩

def subjects (x : Nat) := x < 3
theorem multiple : Plural subjects := ⟨0,1,by simp [subjects],by simp [subjects],by decide⟩

theorem fixed (r : Theory Nat) (h : sameAcross r subjects) :
    Over r subjects := (common _ _ multiple).mp h

def miss (x : Nat) := if x < 3 then x+3 else x
def gaps (eligible : Bool) : Theory Nat :=
  ⟨fun x => subjects x ∨ eligible = true,fun f => 3 ≤ f ∧ f ≤ 5,
    fun x f => 3 ≤ f ∧ f ≤ 5 ∧ miss x ≠ f⟩

theorem misses (eligible : Bool) :
    Seed (gaps eligible) 0 1 ∧ twins (gaps eligible) ∧ answers (gaps eligible) subjects ∧
    ¬ Over (gaps eligible) subjects := by
  have h (x y : Nat) : ∃ f, (gaps eligible).form f ∧
      (gaps eligible).partakes x f ∧ (gaps eligible).partakes y f := by
    by_cases a : miss x ≠ 3 ∧ miss y ≠ 3
    · exact ⟨3,by simp [gaps,a]⟩
    by_cases b : miss x ≠ 4 ∧ miss y ≠ 4
    · exact ⟨4,by simp [gaps,b]⟩
    exact ⟨5,by simp [gaps]; omega⟩
  refine ⟨⟨.inl (by simp [subjects]),.inl (by simp [subjects]),by decide,h 0 1,?_⟩,
    fun _ _ _ _ _ => h _ _,fun _ _ _ _ _ => h _ _,?_⟩
  · intro f hf k; simp [gaps,miss] at hf k; omega
  · rintro ⟨f,t,u⟩
    have i := (u 0 (by simp [subjects])).2.2
    have j := (u 1 (by simp [subjects])).2.2
    have k := (u 2 (by simp [subjects])).2.2
    simp [gaps,miss] at i j k t
    omega

theorem two_scopes :
    ¬ SelfPredication (gaps false) ∧ SelfPredication (gaps true) ∧
    ¬ Over (gaps false) subjects ∧ ¬ Over (gaps true) subjects := by
  refine ⟨?_,fun _ _ => .inr rfl,(misses false).2.2.2,(misses true).2.2.2⟩
  intro h
  have k := h 3 (by simp [gaps])
  simp [gaps,subjects] at k

-- A compatible infinite supply, with the three subjects kept distinct
-- from all the explanatory Forms.
def tall : Theory Nat :=
  ⟨fun _ => True,fun f => 3 ≤ f,fun x f => 3 ≤ f ∧ x < f⟩

theorem room :
    Seed tall 0 1 ∧ sameAcross tall subjects ∧ SelfPredication tall ∧
      twins tall ∧ inheritFrom tall := by
  refine ⟨⟨trivial,trivial,by decide,⟨3,by simp [tall]⟩,fun _ _ h => Nat.lt_irrefl _ h.2⟩,
    ⟨3,by simp [tall],?_⟩,fun _ _ => trivial,?_,?_⟩
  · simp [subjects,tall]; omega
  · intro x y _ _ _; exact ⟨x+y+3,by simp [tall]; omega⟩
  · intro x y z _ _ h k
    exact ⟨k.1,Nat.lt_trans h.2 k.2⟩

theorem stronger (r : Theory Nat) (start : Seed r 0 1)
    (hl : ∀ x, subjects x → r.large x)
    (pairs : twins r) (self : SelfPredication r) (carry : inheritFrom r) :
    Over r subjects ∧ goal r 0 1 := by
  have om := combine r start pairs self carry
  refine ⟨?_,original start om self⟩
  obtain ⟨f,hf,h⟩ := om [0,1,2] ⟨0,1,by simp,by simp,by decide⟩
    (by intro x hx; apply hl; simp at hx; unfold subjects; omega)
  refine ⟨f,hf,fun x hx => h x ?_⟩
  simp; unfold subjects at hx; omega

def one : Theory Nat := ⟨subjects,fun x => x = 3,fun x y => subjects x ∧ y = 3⟩
theorem ceiling :
    Seed one 0 1 ∧ sameAcross one subjects ∧ FiniteOM one ∧ ¬ goal one 0 1 := by
  refine ⟨⟨by simp [one,subjects],by simp [one,subjects],by decide,
    ⟨3,by simp [one,subjects]⟩,?_⟩,⟨3,rfl,fun _ _ h k _ => ⟨⟨h,rfl⟩,⟨k,rfl⟩⟩⟩,
    fun _ _ ok => ⟨3,rfl,fun x hx => ⟨ok x hx,rfl⟩⟩,?_⟩
  · simp [NonIdentity,one,subjects]
  · rintro ⟨_,⟨f,_,inj⟩,_⟩
    exact Nat.noConfusion (inj 0 1 (Eq.trans (f 0) (Eq.symm (f 1))))

theorem hub (p : X → Prop) (x y : X) (hx : p x) (hy : p y) (d : x ≠ y)
    (pairs : answers s p)
    (only : ∀ f g, s.form f → s.form g → s.partakes x f → s.partakes x g → f = g) :
    Over s p := by
  obtain ⟨f,t,h,_⟩ := pairs x y hx hy d
  refine ⟨f,t,?_⟩
  intro z hz
  by_cases e : x = z
  · exact e ▸ h
  obtain ⟨g,u,v,w⟩ := pairs x z hx hz e
  rwa [only _ _ t u h v]

-- Separate the property predicated from eligibility for comparison.
def restrictTo (eligible : X → Prop) : Theory X :=
  {s with large := fun x => eligible x ∧ s.large x}

def onlySame (self : Bool) : Theory Nat :=
  ⟨fun _ => True,fun f => f = 3,
   fun x f => f = 3 ∧ (subjects x ∨ (self = true ∧ x = 3))⟩
def expanded (x : Nat) := subjects x ∨ x = 3

theorem stopped (self : Bool) :
    (onlySame self).large 3 ∧ SelfPredication (onlySame self) ∧
    UniqueForm (onlySame self) ∧ sameAcross (onlySame self) subjects ∧
    ¬ goal (onlySame self) 0 1 := by
  refine ⟨trivial,fun _ _ => trivial,fun _ _ x y => Eq.trans x (Eq.symm y),
    ⟨3,rfl,fun _ _ x y _ => ⟨⟨rfl,.inl x⟩,rfl,.inl y⟩⟩,?_⟩
  rintro ⟨_,⟨f,_,inj⟩,_⟩
  exact Nat.noConfusion (inj 0 1 (Eq.trans (f 0) (Eq.symm (f 1))))

theorem exemption :
    NonIdentity (onlySame false) ∧
    FiniteOM (restrictTo (onlySame false) subjects) ∧
    ¬ SelfPredication (restrictTo (onlySame false) subjects) ∧
    ¬ Over (onlySame false) expanded := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [NonIdentity,onlySame,subjects]
  · intro xs _ ok
    exact ⟨3,rfl,fun x hx => ⟨rfl,.inl (ok x hx).1⟩⟩
  · intro h; have := (h 3 rfl).1; simp [subjects] at this
  · rintro ⟨f,h,k⟩; have := k 3 (.inr rfl); simp [onlySame,subjects] at this

theorem self_participation :
    ¬ NonIdentity (onlySame true) ∧
    FiniteOM (restrictTo (onlySame true) expanded) ∧
    SelfPredication (restrictTo (onlySame true) expanded) ∧
    sameAcross (onlySame true) expanded := by
  have accepts (x : Nat) (h : expanded x) : (onlySame true).partakes x 3 :=
    ⟨rfl,h.imp_right (fun e => ⟨rfl,e⟩)⟩
  exact ⟨fun h => h 3 rfl (accepts _ (.inr rfl)),
    fun _ _ ok => ⟨3,rfl,fun x hx => accepts _ (ok x hx).1⟩,
    fun _ e => ⟨.inr e,trivial⟩,
    ⟨3,rfl,fun x y hx hy _ => ⟨accepts _ hx,accepts _ hy⟩⟩⟩

theorem contradiction (root : X) (f : s.form root) (unique : UniqueForm s)
    (ni : NonIdentity s) (eligible : X → Prop) (inScope : eligible root) :
    ¬ Over s eligible := by
  rintro ⟨g,h,k⟩
  have e := unique g root h f
  subst g
  exact ni _ f (k _ inScope)

theorem again (start : Seed s a b) (eligible : X → Prop)
    (left : eligible a) (right : eligible b)
    (applyTo : ∀ f, s.form f → eligible f) (self : SelfPredication s)
    (full : FiniteOM (restrictTo s eligible)) : goal s a b := by
  have h : Seed (restrictTo s eligible) a b :=
    ⟨⟨left,start.left⟩,⟨right,start.right⟩,start.diff,start.answer,start.ni⟩
  exact original (m := restrictTo s eligible) h full (fun f k => ⟨applyTo f k,self f k⟩)

theorem distinction :
    SelfPredication (gaps true) ∧ answers (gaps true) subjects ∧
    twins (restrictTo (gaps true) subjects) ∧
    ¬ Over (restrictTo (gaps true) subjects) subjects :=
  ⟨two_scopes.2.1,(misses true).2.2.1,fun x y h k =>
    (misses true).2.1 x y h.2 k.2,two_scopes.2.2.2⟩

end Revision

end Philosophy.Arguments.ThirdMan
end
