module

public import Philosophy.Arguments.ThirdMan.Reconstruction

/-!
# Plato — The Third Man regress

When the Form is considered in thought, does the enlarged survey still require further Forms?
-/

@[expose] public section
namespace Philosophy.Arguments.ThirdMan

namespace Comparison
open Reconstruction
variable {X : Type} {m : Theory X} {a b : X}
structure Seed (s : Theory X) (x y : X) : Prop where
  left : s.large x
  right : s.large y
  diff : x ≠ y
  answer : ∃ f, s.form f ∧ s.partakes x f ∧ s.partakes y f
  ni : NonIdentity s

def goal (s : Theory X) (x y : X) :=
  ∃ t, Tower s t ∧ ∀ n, s.partakes x (t n) ∧ s.partakes y (t n)
def about (s : Theory X) (x y : X) (obj : X → X) :=
  ∀ f, s.form f → s.form (obj f) ∧ f ≠ obj f ∧
      s.partakes x (obj f) ∧ s.partakes y (obj f)
def addCurrent (s : Theory X) (obj : X → X) :=
  ∀ f, s.form f → s.partakes f (obj f)
def survey (s : Theory X) (x y : X) (obj : X → X) :=
  ∀ fs : List X, (∀ f ∈ fs, s.form f) → ∃ t, s.form t ∧ s.form (obj t) ∧
    s.partakes x (obj t) ∧ s.partakes y (obj t) ∧ ∀ f ∈ fs, s.partakes f (obj t)

theorem original (h : Seed m a b) (om : FiniteOM m) (sp : SelfPredication m) :
    goal m a b := regress m a b h.left h.right h.diff om sp h.ni
theorem coverage (h : Seed m a b) (obj : X → X) (s : survey m a b obj) :
    goal m a b := by
  let n : Theory X := {m with large := fun x => x = a ∨ x = b ∨ m.form x}
  have om : FiniteOM n := by
    intro xs _ ok
    classical
    obtain ⟨t,_,g,p,q,k⟩ := s (xs.filter (fun x => decide (m.form x)))
      (by simp)
    refine ⟨obj t,g,?_⟩
    intro x hx
    rcases ok x hx with rfl|rfl|f
    · exact p
    · exact q
    · exact k x (by simp [f,hx])
  exact regress n a b (.inl rfl) (.inr (.inl rfl)) h.diff om
    (fun _ f => .inr (.inr f)) h.ni

def pair (eligible : Bool) : Theory Nat :=
  ⟨fun x => x < 2 ∨ eligible = true,fun x => x = 2 ∨ x = 3,
     fun x f => (f = 2 ∨ f = 3) ∧ x ≠ f⟩
def swap (x : Nat) := if x = 2 then 3 else 2
theorem pair_case (e : Bool) :
    Seed (pair e) 0 1 ∧ about (pair e) 0 1 swap ∧ addCurrent (pair e) swap ∧
    ¬goal (pair e) 0 1 := by
  refine ⟨⟨.inl (by decide),.inl (by decide),by decide,
    ⟨2,by simp [pair]⟩,fun _ _ h => h.2 rfl⟩,?_,?_,?_⟩
  · intro x hx; simp [pair,swap] at *; split <;> omega
  · intro x hx; simp [pair,swap] at *; split <;> omega
  · rintro ⟨t,⟨f,_,u⟩,_⟩
    have p := f 0; have q := f 1; have r := f 2
    have e1 := u 0 1; have e2 := u 0 2; have e3 := u 1 2
    simp [pair] at p q r; omega
theorem omitted :
    FiniteOM (pair false) ∧ ¬ SelfPredication (pair false) ∧
    SelfPredication (pair true) := by
  refine ⟨?_,fun h => absurd (h 2 (.inl rfl)) (by simp [pair]),fun _ _ => .inr rfl⟩
  intro xs _ ok
  refine ⟨2,.inl rfl,?_⟩
  intro x hx; have := ok x hx; simp [pair] at *; omega

def item : Theory Nat := ⟨fun _ => True,fun x => x = 2,fun x f => f = 2 ∧ x < 2⟩
theorem first_thought :
    Seed item 0 1 ∧ SelfPredication item ∧
    (∃ t : Nat, t ≠ 2 ∧ ¬item.form t ∧ swap t = 2 ∧ item.form (swap t) ∧
      item.partakes 0 (swap t) ∧ item.partakes 1 (swap t)) ∧ ¬goal item 0 1 := by
  refine ⟨⟨trivial,trivial,by decide,⟨2,by simp [item]⟩,
    fun _ _ h => by simp [item] at h; omega⟩,fun _ _ => trivial,⟨3,by simp [item,swap]⟩,?_⟩
  rintro ⟨t,⟨f,_,u⟩,_⟩
  exact Nat.noConfusion (u 0 1 ((f 0).trans (f 1).symm))

theorem model :
    Seed levels 0 1 ∧ FiniteOM levels ∧ SelfPredication levels ∧
    about levels 0 1 Nat.succ ∧ addCurrent levels Nat.succ ∧
    Transitive levels ∧ survey levels 0 1 Nat.succ := by
  obtain ⟨_,om,sp,ni,tr⟩ := hierarchy_model
  refine ⟨⟨trivial,trivial,by decide,⟨2,by simp [levels]⟩,ni⟩,om,sp,?_,?_,tr,?_⟩
  · intro f h; simp [levels] at *; omega
  · intro f h; simp [levels] at *; omega
  · intro fs _
    have many : Plural (fun x => x ∈ 0::1::fs) := ⟨0,1,by simp,by simp,by decide⟩
    obtain ⟨g,p,q⟩ := om _ many (fun _ _ => trivial)
    refine ⟨g,p,?_,?_,?_,?_⟩
    · simp [levels] at *; omega
    · simp [levels] at *; omega
    · simp [levels] at *; omega
    · intro f hf; have := q f (by simp [hf]); simp [levels] at *; omega

theorem specific :
    about levels 0 1 swap ∧ levels.form 3 ∧ ¬levels.partakes 3 (swap 3) ∧
      goal levels 0 1 := by
  refine ⟨?_,by simp [levels],by simp [levels,swap],
    original model.1 model.2.1 model.2.2.1⟩
  intro f h; simp [levels,swap] at *; split <;> omega

theorem transmit (h : Seed m a b) (obj : X → X) (r : about m a b obj)
    (p : addCurrent m obj) (tr : Transitive m) :
    ∃ t, Tower m t ∧ (∀ n, m.partakes a (t n) ∧ m.partakes b (t n)) ∧
      ∀ n, t (n+1) = obj (t n) := by
  obtain ⟨f,hf,x,y⟩ := h.answer
  let t : Nat → X := Nat.rec f (fun _ u => obj u)
  have good (i : Nat) : m.form (t i) := by
    induction i with
    | zero => exact hf
    | succ i ih => exact (r _ ih).1
  have edge (i : Nat) : m.partakes (t i) (t (i+1)) := p _ (good i)
  have up (i j : Nat) (lt : i < j) : m.partakes (t i) (t j) := by
    induction j with
    | zero => omega
    | succ n ih =>
      by_cases e : i = n
      · subst i; exact edge n
      · exact tr _ _ _ (ih (by omega)) (edge n)
  have unique (i j : Nat) (e : t i = t j) : i = j := by
    have no (l k : Nat) (q : t l = t k) : ¬l < k :=
      fun v => h.ni _ (good k) (by have u := up l k v; rw [q] at u; exact u)
    have h1 := no i j e; have h2 := no j i e.symm; omega
  refine ⟨t,⟨good,up,unique⟩,?_,fun _ => rfl⟩
  intro n; cases n with
  | zero => exact ⟨x,y⟩
  | succ n => exact (r _ (good n)).2.2

def thin : Theory Nat :=
  {levels with partakes := fun x f => 2 ≤ f ∧ (x < 2 ∨ f = x+1)}
theorem long :
    Seed thin 0 1 ∧ SelfPredication thin ∧ about thin 0 1 Nat.succ ∧
    addCurrent thin Nat.succ ∧ (∀ n, thin.form (n+2)) ∧ ¬goal thin 0 1 := by
  refine ⟨⟨trivial,trivial,by decide,⟨2,by simp [thin,levels]⟩,?_⟩,
    fun _ _ => trivial,?_,?_,?_,?_⟩
  · intro f hf h; simp [thin,levels] at *; omega
  · intro f hf; simp [thin,levels] at *; omega
  · intro f hf; simp [thin,levels] at *; omega
  · intro n; simp [thin,levels]
  · rintro ⟨t,⟨f,p,u⟩,_⟩
    have l := f 0; have k := p 0 1 (by decide); have z := p 0 2 (by decide)
    have d := u 1 2; simp [thin,levels] at l k z; omega

def flip (i : Nat) := if i % 2 = 0 then i+1 else i-1
theorem circles :
    survey levels 0 1 flip ∧ about levels 0 1 flip ∧
    ¬∃ t, Tower levels t ∧ ∀ i, t (i+1) = flip (t i) := by
  have rev (n : Nat) : flip (flip n) = n := by unfold flip; split <;> split <;> omega
  have ok (n : Nat) (p : 2 ≤ n) : 2 ≤ flip n := by unfold flip; split <;> omega
  constructor
  · intro fs h
    obtain ⟨t,_,f,r,s,p⟩ := model.2.2.2.2.2.2 fs h
    refine ⟨flip t.succ,ok _ f,?_⟩; rw [rev]; exact ⟨f,r,s,p⟩
  constructor
  · intro f h; have := ok f h; simp [levels,flip] at *; split <;> omega
  · rintro ⟨t,⟨_,_,u⟩,p⟩
    have i := p 1; rw [p 0,rev] at i
    exact Nat.noConfusion (u 2 0 i)

theorem restored (h : Seed m a b) (om : FiniteOM m)
    (sp : SelfPredication m) (obj : X → X) (r : about m a b obj) :
    goal m a b ∧ ∀ f, m.form f → f ≠ obj f :=
  ⟨original h om sp,fun f hf => (r f hf).2.1⟩
theorem specific_rule (obj : X → X) (p : addCurrent m obj) (f : X) (hf : m.form f) :
    m.partakes f (obj f) := p f hf

theorem inheritance :
    Seed (pair false) 0 1 ∧ about (pair false) 0 1 swap ∧ addCurrent (pair false) swap ∧
    FiniteOM (pair false) ∧ ¬goal (pair false) 0 1 :=
  ⟨(pair_case false).1,(pair_case false).2.1,(pair_case false).2.2.1,
    omitted.1,(pair_case false).2.2.2⟩
end Comparison

end Philosophy.Arguments.ThirdMan
end
