module

public import Philosophy.Arguments.SelfMembership.Reconstruction

/-!
# Russell — Self-membership

Does diagonal reversal rule out the proposed representation or association on the assumptions
given?
-/

@[expose] public section
namespace Philosophy.Arguments.SelfMembership

namespace Comparison
open Reconstruction

variable {U I : Type}

-- At an individual, only the two implications at this argument matter.
theorem direct (mem : U → U → Prop) (r : U)
    (down : mem r r → ¬ mem r r) (up : ¬ mem r r → mem r r) : False :=
  contradiction down up

theorem outside_code (mem : U → U → Prop) (r : U) (initial : U → Prop)
    (h : ∀ x, initial x ∨ x = r → (mem x r ↔ Diagonal mem x)) : False :=
  direct mem r (h r (.inr rfl)).mp (h r (.inr rfl)).mpr

def pair (x r : Bool) := x ≠ r
theorem witnesses :
    (∀ x, two x false → Diagonal two x) ∧
    (∃ C : Bool → Prop, (∀ x, C x ↔ Diagonal two x) ∧ C false ∧ ¬ C true) ∧
    (∀ x, x ≠ true → (pair x true ↔ Diagonal pair x)) ∧
    pair false true ∧ ¬ pair true true ∧ ¬ Represents pair (Diagonal pair) true := by
  refine ⟨halves.1,⟨Diagonal two,fun _ => Iff.rfl,?_,?_⟩,?_,by simp [pair],by simp [pair],
    fun h => single_instance ⟨_,h⟩⟩
  · simp [Diagonal,two]
  · exact fun n => n rfl
  · intro x h; simp [pair,Diagonal] at *; exact h

-- p is a singular proposition. i indexes an admitted range of propositions.
structure System (U I : Type) where
  among : U → I → Prop
  product : I → U

variable (s : System U I)
def W (x : U) := ∃ i, s.product i = x ∧ ¬ s.among x i
def Closed := ∃ d, ∀ x, s.among x d ↔ W s x
def Unique := ∀ i j, s.product i = s.product j → i = j
def Recover := ∀ i j, s.product i = s.product j →
  (s.among (s.product j) i ↔ s.among (s.product j) j)

theorem at_product (d : I) (hd : ∀ x, s.among x d ↔ W s x) :
    s.among (s.product d) d ∧
      ∃ i, s.product i = s.product d ∧ ¬ s.among (s.product d) i := by
  have yes : s.among (s.product d) d := by
    apply Classical.byContradiction
    intro no
    exact no ((hd _).mpr ⟨d,rfl,no⟩)
  exact ⟨yes,(hd _).mp yes⟩

-- This direct version constructs the contradiction intuitionistically.
theorem one_bit (h : Closed s) (read : Recover s) : False := by
  obtain ⟨d,hd⟩ := h
  apply contradiction (p := s.among (s.product d) d)
  · intro yes
    obtain ⟨i,e,no⟩ := (hd _).mp yes
    exact fun y => no ((read i d e).mpr y)
  · exact fun no => (hd _).mpr ⟨d,rfl,no⟩

theorem by_identity (h : Closed s) (idn : Unique s) : False :=
  one_bit s h (fun i j e => by obtain rfl := idn i j e; exact Iff.rfl)

-- The index is a range, not a proposition. Collapse products to truth values.
noncomputable def collapse : System Bool (Bool → Prop) := by
  classical
  exact ⟨fun b c => c b, fun c => if ∀ b, c b → b = true then true else false⟩

theorem truth_only : Closed collapse ∧
    (∀ c, collapse.product c = true ↔ ∀ b, c b → b = true) ∧
    (∃ c, collapse.product c = true) ∧ (∃ c, collapse.product c = false) ∧
    ¬ Recover collapse ∧ ¬ Unique collapse := by
  have c : Closed collapse := ⟨W collapse,fun _ => Iff.rfl⟩
  exact ⟨c,fun _ => by simp [collapse],⟨fun _ => False,by simp [collapse]⟩,
    ⟨fun _ => True,by simp [collapse]⟩,one_bit _ c,by_identity _ c⟩

inductive Code where | pack : (Bool → Prop) → Code
theorem separate :
    (∀ c d, Code.pack c = Code.pack d → c = d) ∧
    ∀ c (b : Bool), (Sum.inr (Code.pack c) : Bool ⊕ Code) ≠ .inl b := by
  exact ⟨fun _ _ h => Code.pack.inj h,fun _ _ e => by cases e⟩

-- Tracking available premises rather than evaluating contradictory theories.
inductive Strength where | truth | member | index deriving DecidableEq
open Strength
inductive Data where
  | singular (up down tested : Bool)
  | plural
  | association (eligible closed : Bool) (key : Strength)
open Data
inductive Rule where | selfOnly | russell | weaker deriving DecidableEq
open Rule
def licenses (r : Rule) : Data → Bool
  | singular up down tested => up && down && tested
  | plural => false
  | association eligible closed key =>
      eligible && closed && (r != selfOnly) && (key == index || (r == weaker && key == member))

def applies : Strength → Prop
  | truth => ∃ t : U → Prop, ∀ i, t (s.product i) ↔ ∀ p, s.among p i → t p
  | member => Recover s
  | index => Unique s

theorem sound_link (r : Rule) (a b : Bool) (k : Strength)
    (permit : licenses r (association a b k) = true)
    (closed : b = true → Closed s) (holds : applies s k) : False := by
  have input : b = true := by simp [licenses] at permit; grind
  cases k
  · simp [licenses] at permit
  · exact one_bit s (closed input) holds
  · exact by_identity s (closed input) holds

theorem sound_local (m : U → U → Prop) (x : U) (r : Rule) (a b c : Bool)
    (permit : licenses r (singular a b c) = true)
    (up : a = true → c = true → ¬ m x x → m x x)
    (down : b = true → c = true → m x x → ¬ m x x) : False := by
  simp [licenses] at permit
  exact direct m x (down permit.1.2 permit.2) (up permit.1.1 permit.2)

def extendTo (initial : Bool → Prop) (x : Bool) := initial x ∨ x = true
theorem root_checks (r : Rule) :
    licenses r (singular true true true) = true ∧
    licenses r (singular false true true) = false ∧
    licenses r plural = false ∧
    licenses r (singular true true false) = false ∧
    (∀ initial, extendTo initial true) ∧
    licenses r (singular true true (false || true)) = true := by
  exact ⟨rfl,rfl,rfl,rfl,fun _ => .inr rfl,rfl⟩

theorem order (r : Rule) :
    (licenses r (association true true index) = true ↔ r ≠ selfOnly) ∧
    licenses r (association true true truth) = false ∧
    (licenses r (association true true member) = true ↔ r = weaker) ∧
    licenses r (association false true index) = false ∧
    (∀ k, licenses r (association true false k) = false) := by
  cases r <;> refine ⟨by decide,rfl,by decide,rfl,fun _ => rfl⟩

-- Two genuinely different ranges with one product and matching membership
-- of that product. Their shared omission keeps the diagonal range out.
def duplicate : System Bool Bool :=
  ⟨fun x i => x = true ∧ i = true,fun _ => false⟩
theorem weaker_premise : Recover duplicate ∧ ¬ Unique duplicate ∧
    ¬ Closed duplicate ∧ duplicate.among true true ∧ ¬ duplicate.among true false := by
  have same : Recover duplicate := by simp [Recover,duplicate]
  exact ⟨same,fun h => Bool.noConfusion (h false true rfl),fun h => one_bit _ h same,
    ⟨rfl,rfl⟩,fun h => Bool.noConfusion h.2⟩

theorem truth_collision :
    collapse.product (fun _ => False) = collapse.product (fun x => x = true) ∧
    (¬ (fun _ : Bool => False) (collapse.product (fun _ => False))) ∧
    (fun x => x = true) (collapse.product (fun x => x = true)) := by simp [collapse]

-- One actual collision, without excluding all many-to-one codes.
theorem essential (d : I) (hd : ∀ p, s.among p d ↔ W s p) :
    ¬ (∀ i, s.product i = s.product d →
        s.among (s.product d) d → s.among (s.product d) i) := by
  intro propagate
  exact contradiction (p := s.among (s.product d) d)
    (fun a b => by obtain ⟨i,h,n⟩ := (hd _).mp a; exact n (propagate i h b))
    (fun no => (hd _).mpr ⟨d,rfl,no⟩)

abbrev RangeOf (X : Type) := (X → Prop) → Prop
def ints (X : Type) : System (X → Prop) (RangeOf X) :=
  ⟨fun x c => c x,fun c w => ∀ p, c p → p w⟩
def adjoin (X : Type) (c : RangeOf X) : RangeOf X :=
  fun p => c p ∨ p = (ints X).product c

theorem extension (X : Type) : Closed (ints X) ∧ ¬ Recover (ints X) :=
  have h : Closed (ints X) := ⟨W (ints X),fun _ => Iff.rfl⟩
  ⟨h,one_bit _ h⟩

theorem equivalent (X : Type) (c : RangeOf X) :
    (ints X).product c = (ints X).product (adjoin X c) := by
  funext w
  apply propext
  constructor
  · rintro h p (m|rfl)
    · exact h p m
    · exact h
  · exact fun h p m => h p (.inl m)

theorem attitude (X : Type) (c : RangeOf X)
    (believe : RangeOf X → Prop) (yes : believe c) (no : ¬ believe (adjoin X c)) :
    ¬ ∃ take : (X → Prop) → Prop, ∀ d, believe d ↔ take ((ints X).product d) := by
  rintro ⟨take,h⟩
  apply no
  apply (h _).mpr
  rw [← equivalent]
  exact (h _).mp yes

abbrev Point := Bool × Bool
def left (w : Point) := w.1 = true
def right (w : Point) := w.2 = true
def both : RangeOf Point := fun p => p = left ∨ p = right
theorem two_properties : left (true,true) ∧ right (true,true) ∧ left ≠ right ∧
    (ints Point).product both (true,true) ∧ ¬ (ints Point).product both (false,true) ∧
    ¬ both ((ints Point).product both) ∧
    adjoin Point both ((ints Point).product (adjoin Point both)) := by
  refine ⟨rfl,rfl,fun e => Bool.noConfusion (show right (true,false) from by rw [← e]; rfl),?_,fun h => Bool.noConfusion (h left (.inl rfl)),?_,
    .inr (equivalent _ _).symm⟩
  · rintro p (rfl|rfl) <;> rfl
  · rintro (h|h)
    · have k : (ints Point).product both (true,false) := by rw [h]; rfl
      exact Bool.noConfusion (k right (.inr rfl))
    · have k : (ints Point).product both (false,true) := by rw [h]; rfl
      exact Bool.noConfusion (k left (.inl rfl))

theorem presentation :
    ¬ ∃ take : (Point → Prop) → Prop, ∀ d : RangeOf Point,
      (¬ d ((ints Point).product both)) ↔ take ((ints Point).product d) :=
  attitude Point both (fun d => ¬ d ((ints Point).product both)) two_properties.2.2.2.2.2.1
    (fun h => h (.inr rfl))

end Comparison

end Philosophy.Arguments.SelfMembership
end
