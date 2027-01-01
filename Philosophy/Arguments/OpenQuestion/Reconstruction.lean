module

public import Std

/-!
# Moore — The open question argument

If it still makes sense to ask whether something we desire to desire is good, what does that
tell us about goodness?
-/

@[expose] public section
namespace Philosophy.Arguments.OpenQuestion

/-! The open question and a finite descriptive language. An evaluation
    point can be a supposition entertained while considering one object.
    It need not be a metaphysically possible world. -/
namespace Reconstruction

variable {S : Type}
abbrev Facts (S : Type) := S → Nat → Bool

/-- Finite Boolean decision trees over a countable descriptive basis. -/
inductive Test where
  | answer (b : Bool)
  | ask (i : Nat) (yes no : Test)
open Test
def value (A : Facts S) (x : S) : Test → Bool
  | answer b => b
  | ask i y n => if A x i then value A x y else value A x n

def width : Test → Nat
  | answer _ => 0
  | ask i y n => max (i+1) (max (width y) (width n))

def Same (A : Facts S) (m : Nat) (x y : S) := ∀ i, i < m → A x i = A y i
def Settled (C : S → Prop) (A : Facts S) (G : S → Bool) (n : Nat) :=
  ∀ x y, C x → C y → Same A n x y → G x = G y

def Expresses (C : S → Prop) (A : Facts S) (G : S → Bool) (q : Test) :=
  ∀ x, C x → value A x q = G x

def Open (C : S → Prop) (A : Facts S) (G : S → Bool) (q : Test) :=
  (∃ x, C x ∧ value A x q = true ∧ G x = true) ∧
  (∃ y, C y ∧ value A y q = true ∧ G y = false)

variable {C : S → Prop} {A : Facts S} {G : S → Bool} {x y : S} {q : Test}

theorem blocks (h : Open C A G q) : ¬Expresses C A G q := by
  obtain ⟨y,c,v,g⟩ := h.2
  intro eq
  rw [eq y c, g] at v
  cases v

theorem local_agreement (q : Test) (h : Same A (width q) x y) :
    value A x q = value A y q := by
  induction q with
  | answer _ => rfl
  | ask i t u ih iu =>
    unfold Same at h
    rw [width] at h
    have hi := h i (by omega)
    have ht := ih (fun j hj => h j (by omega))
    have hu := iu (fun j hj => h j (by omega))
    simp only [value,hi,ht,hu]

/-- Build a test on a finite initial segment. Each branch uses the
    shorter segment on the points still live after its last query. -/
theorem construct (m : Nat) (decides : Settled C A G m) :
    ∃ q, width q ≤ m ∧ Expresses C A G q := by
  induction m generalizing C with
  | zero =>
    by_cases h : ∃ x, C x
    · obtain ⟨a,c⟩ := h
      exact ⟨answer (G a), Nat.le_refl _, fun b cb =>
        decides a b c cb (fun _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
    · exact ⟨answer false,Nat.le_refl _,fun x cx => (h ⟨x,cx⟩).elim⟩
  | succ m ih =>
    have step (b : Bool) : Settled (fun x => C x ∧ A x m = b) A G m := by
      intro x y px py h
      apply decides x y px.1 py.1
      intro i ilt
      by_cases e : i = m
      · rw [e]
        exact px.2.trans py.2.symm
      exact h i (by omega)
    obtain ⟨t,bt,ht⟩ := ih (step true)
    obtain ⟨u,bu,hu⟩ := ih (step false)
    refine ⟨ask m t u,by rw [width]; omega,?_⟩
    intro x hx
    cases hb : A x m
    · simpa [value,hb] using hu x ⟨hx,hb⟩
    · simpa [value,hb] using ht x ⟨hx,hb⟩

theorem expressive_iff (C : S → Prop) (A : Facts S) (G : S → Bool) :
    (∃ q, Expresses C A G q) ↔ ∃ m, Settled C A G m := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨width q, fun x y cx cy s =>
      ((h x cx).symm.trans (local_agreement q s)).trans (h y cy)⟩
  · rintro ⟨m,h⟩
    obtain ⟨q,_,e⟩ := construct m h
    exact ⟨q,e⟩

/-- A new pair of witnesses may be needed for every finite fragment. -/
theorem no_analysis (C : S → Prop) (A : Facts S) (G : S → Bool) :
    (¬∃ q, Expresses C A G q) ↔
    ∀ n, ∃ x y, C x ∧ C y ∧ Same A n x y ∧ G x ≠ G y := by
  rw [expressive_iff]
  constructor
  · intro h n
    apply Classical.byContradiction
    intro none
    exact h ⟨n, fun x y cx cy same => Classical.byContradiction
      (fun g => none ⟨x,y,cx,cy,same,g⟩)⟩
  · rintro h ⟨m,hm⟩
    obtain ⟨x,y,cx,cy,s,g⟩ := h m
    exact g (hm x y cx cy s)

/-- A stronger test. Every satisfiable descriptive condition leaves
    both answers live when affirmed. Contradictions are excluded. -/
def AlwaysOpen (C : S → Prop) (A : Facts S) (G : S → Bool) :=
  ∀ q, (∃ x, C x ∧ value A x q = true) → Open C A G q

theorem moore (live : ∃ x, C x) (h : AlwaysOpen C A G) :
    ¬∃ q, Expresses C A G q := by
  obtain ⟨a,ha⟩ := live
  obtain ⟨b,hb,_,gb⟩ := (h (answer true) ⟨a,ha,rfl⟩).1
  rintro ⟨q,e⟩
  exact blocks (h q ⟨b,hb,(e b hb).trans gb⟩) e

/-- In a fixed descriptive vocabulary the positive test demands
    variation inside every inhabited cell, even away from disputed cases. -/
theorem open_iff (C : S → Prop) (A : Facts S) (G : S → Bool) :
    AlwaysOpen C A G ↔ ∀ m x, C x → ∀ b, ∃ y, C y ∧ Same A m x y ∧ G y = b := by
  constructor
  · intro h m x cx b
    classical
    let cell (a : S) := decide (Same A m x a)
    have stable : Settled C A cell m := by
      intro y z _ _ yz
      have e : Same A m x y ↔ Same A m x z :=
        ⟨fun s i hi => (s i hi).trans (yz i hi),
         fun s i hi => (s i hi).trans (yz i hi).symm⟩
      simp [cell,e]
    obtain ⟨q,_,test⟩ := construct m stable
    have hit : value A x q = true := by
      rw [test _ cx]
      exact decide_eq_true (fun _ _ => rfl)
    have ans := h q ⟨x,cx,hit⟩
    have choose : ∃ y, C y ∧ value A y q = true ∧ G y = b := by
      cases b
      · exact ans.2
      · exact ans.1
    obtain ⟨y,cy,t,g⟩ := choose
    exact ⟨y,cy,of_decide_eq_true ((test _ cy).symm.trans t),g⟩
  · rintro h q ⟨x,cx,v⟩
    have one (b : Bool) : ∃ y, C y ∧ value A y q = true ∧ G y = b := by
      obtain ⟨y,cy,s,g⟩ := h (width q) x cx b
      exact ⟨y,cy,(local_agreement q s).symm.trans v,g⟩
    exact ⟨one true,one false⟩

namespace Desire
/-- A point records a disposition and an evaluation. The target of
    depth k is A under k iterations of "desire". wants s (k+1) records
    whether the subject desires that target. -/
abbrev Point := Bool × Bool
def wants (s : Point) (d : Nat) := if d = 2 ∨ d = 4 then s.1 else false
def good (s : Point) (d : Nat) := if d = 0 ∨ d = 2 then s.2 else false
def proposal (d : Nat) := ask (d+2) (answer true) (answer false)
def supposition (_ : Point) := True

theorem substitute (s : Point) (d : Nat) :
    value wants s (proposal d) = wants s (d+2) := by
  simp [proposal,value]

/-- At depth two the proposed substitute asks for four desires.
    The appraisal of the second-order desire can vary even with this
    proposed answer, and every descriptive fact here, fixed. -/
theorem nested :
    Open supposition wants (fun s => good s 0) (proposal 0) ∧
    Open (fun s => wants s 2 = true) wants (fun s => good s 2) (proposal 2) ∧
    (∀ i, wants (true,true) i = wants (true,false) i) ∧
    ¬(∃ q, Expresses supposition wants (fun s => good s 2) q) := by
  refine ⟨⟨⟨(true,true),True.intro,rfl,rfl⟩,⟨(true,false),True.intro,rfl,rfl⟩⟩,
    ⟨⟨(true,true),rfl,rfl,rfl⟩,⟨(true,false),rfl,rfl,rfl⟩⟩,
    fun _ => rfl, (no_analysis ..).mpr ?_⟩
  exact fun _ => ⟨(true,true),(true,false),True.intro,True.intro,
    fun _ _ => rfl, Bool.noConfusion⟩

/-- A rival interprets both terms over worlds with a single underlying
    parameter. Compare extensions on *all* such worlds and targets. -/
def world (w : Bool) : Point := (w,w)

theorem synthetic :
    (fun w d => good (world w) d) = (fun w d => wants (world w) (d+2)) ∧
    (∃ w d, good (world w) d = true) ∧ (∃ w d, good (world w) d = false) ∧
    ¬Expresses supposition wants (fun s => good s 0) (proposal 0) := by
  refine ⟨?_,⟨true,0,rfl⟩,⟨false,0,rfl⟩,blocks nested.1⟩
  funext w d
  simp [world,good,wants]
end Desire

namespace Sequence
abbrev Point := (Nat → Bool) × Bool
def facts (s : Point) := s.1
def live (_ : Point) := True
def Often (s : Point) := ∀ m, ∃ i, m ≤ i ∧ facts s i = true
noncomputable def recurrent (s : Point) : Bool := by
  classical
  exact decide (Often s)

theorem tail : AlwaysOpen live facts recurrent := by
  apply (open_iff ..).mpr
  intro m x _ b
  let y : Point := (fun i => if i < m then facts x i else b, false)
  refine ⟨y,True.intro,fun i hi => by simp [facts,y,hi], ?_⟩
  have iff : Often y ↔ b = true := by
    constructor
    · intro h
      obtain ⟨i,ge,ok⟩ := h m
      simpa [facts,y,Nat.not_lt.mpr ge] using ok
    · intro h n
      exact ⟨max n m, Nat.le_max_left _ _, by
        simp [facts,y,Nat.not_lt.mpr (Nat.le_max_right n m),h]⟩
  simp [recurrent,iff]

/-- All the descriptive facts together determine every evaluation,
    even though each finite test leaves the positive question open. -/
theorem supervenes :
    AlwaysOpen live facts recurrent ∧ (¬∃ q, Expresses live facts recurrent q) ∧
    (∀ x y, (∀ i, facts x i = facts y i) → recurrent x = recurrent y) := by
  refine ⟨tail, moore ⟨(fun _ => false,false),True.intro⟩ tail, ?_⟩
  intro x y h
  have e : Often x ↔ Often y := by
    simp only [Often,h]
  simp [recurrent,e]

/-- A richer basis with the infinite condition named by a single
    primitive immediately defeats this indefinability result. -/
noncomputable def richer (s : Point) : Nat → Bool
  | 0 => recurrent s
  | i+1 => facts s i

theorem vocabulary :
    (∀ x i, richer x (i+1) = facts x i) ∧
    ∃ q, Expresses live richer recurrent q := by
  have test : ∀ b : Bool, (if b then true else false) = b := by decide
  exact ⟨fun _ _ => rfl,ask 0 (answer true) (answer false),
    fun x _ => test (recurrent x)⟩
end Sequence

/-- Failure of every definition is weaker than universal openness. One
    sufficient condition for a positive answer can be expressible. -/
theorem one_way :
    let facts : Facts (Bool × Bool) := fun x _ => x.1
    let good : Bool × Bool → Bool := fun x => x.1 || x.2
    (¬∃ q, Expresses (fun _ => True) facts good q) ∧
    ¬AlwaysOpen (fun _ => True) facts good := by
  intro a g
  constructor
  · apply (no_analysis ..).mpr
    exact fun _ => ⟨(false,true),(false,false),True.intro,True.intro,
      fun _ _ => rfl,Bool.noConfusion⟩
  · intro h
    obtain ⟨x,_,s,e⟩ := (open_iff ..).mp h 1 (true,false) True.intro false
    have h1 : x.1 = true := (s 0 (by decide)).symm
    simp [g,h1] at e

end Reconstruction

end Philosophy.Arguments.OpenQuestion
end
