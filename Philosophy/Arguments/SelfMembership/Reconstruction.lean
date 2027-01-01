module

public import Std

/-!
# Russell — Self-membership

What changes if we start with a given set and keep just the members that omit themselves?
-/

@[expose] public section
namespace Philosophy.Arguments.SelfMembership

namespace Reconstruction

-- 'mem x a' reads 'x is a member of a'. The domain and membership
-- relation are arbitrary. No object-level set axioms are built in.
variable {U : Type} {mem : U → U → Prop} {r a : U}

def Represents (mem : U → U → Prop) (p : U → Prop) (a : U) :=
  ∀ x, mem x a ↔ p x

def Diagonal (mem : U → U → Prop) (x : U) := ¬mem x x

def Comprehension (mem : U → U → Prop) :=
  ∀ p, ∃ r, Represents mem p r

theorem contradiction {p : Prop} (outward : p → ¬p) (inward : ¬p → p) : False :=
  let no : ¬p := fun yes => outward yes yes
  no (inward no)

theorem single_instance : ¬∃ r, Represents mem (Diagonal mem) r := by
  rintro ⟨r,h⟩
  exact contradiction (h r).mp (h r).mpr

theorem unrestricted : ¬Comprehension mem :=
  fun h => single_instance (h _)

-- One object satisfies the exclusion direction, another the inclusion
-- direction. They cannot be the same witness.
def two (_ a : Bool) := a = true

theorem halves :
    (∀ x, two x false → Diagonal two x) ∧
    (∀ x, Diagonal two x → two x true) ∧
    ¬(∀ x, Diagonal two x → two x false) ∧
    ¬(∀ x, two x true → Diagonal two x) := by
  have empty (x) : ¬two x false := fun h => Bool.noConfusion h
  have all (x) : two x true := rfl
  exact ⟨fun x h => False.elim (empty x h),fun x _ => all x,
    fun h => empty false (h false (empty false)),fun h => h true (all true) (all true)⟩

def Separates (mem : U → U → Prop) (a : U) (p : U → Prop) (r : U) :=
  Represents mem (fun x => mem x a ∧ p x) r

def Separation (mem : U → U → Prop) := ∀ a p, ∃ r, Separates mem a p r
def DiagonalSeparation (mem : U → U → Prop) :=
  ∀ a, ∃ r, Separates mem a (Diagonal mem) r
def Universal (mem : U → U → Prop) (a : U) := ∀ x, mem x a
def Extensional (mem : U → U → Prop) :=
  ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b

-- Substituting r now proves that *r lies outside the bounding set*.
theorem outside (h : Separates mem a (Diagonal mem) r) :
    ¬mem r r ∧ ¬mem r a := by
  have no : ¬mem r r := fun yes => ((h r).mp yes).2 yes
  exact ⟨no,fun inside => no ((h r).mpr ⟨inside,no⟩)⟩

theorem missing (sep : DiagonalSeparation mem) (a : U) :
    ∃ r, Diagonal mem r ∧ ¬mem r a := by
  obtain ⟨r,h⟩ := sep a
  exact ⟨r,outside h⟩

theorem no_universal (sep : DiagonalSeparation mem) : ¬∃ a, Universal mem a := by
  rintro ⟨a,all⟩
  obtain ⟨r,_,out⟩ := missing sep a
  exact out (all r)

-- Once arbitrary separation is available, the only obstruction to
-- representation is the absence of a single bound for the instances.
theorem bound_criterion (sep : Separation mem) (p : U → Prop) :
    (∃ r, Represents mem p r) ↔ ∃ a, ∀ x, p x → mem x a := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,fun x => (h x).mpr⟩
  · rintro ⟨a,bound⟩
    obtain ⟨r,h⟩ := sep a p
    exact ⟨r,fun x => (h x).trans ⟨And.right,fun yes => ⟨bound x yes,yes⟩⟩⟩

-- Filtering again yields the same members. Only identity uses extensionality.
theorem idempotent (ext : Extensional mem) {s : U}
    (h : Separates mem a (Diagonal mem) r) (again : Separates mem r (Diagonal mem) s) :
    s = r := by
  apply ext
  intro x
  exact (again x).trans ⟨And.left,fun yes => ⟨yes,((h x).mp yes).2⟩⟩

-- No universal object, yet both singletons contain themselves.
-- The required empty collection has no representative.
theorem no_bound_insufficient :
    (¬∃ a, Universal (@Eq Bool) a) ∧ ¬DiagonalSeparation (@Eq Bool) := by
  constructor
  · rintro ⟨a,h⟩
    exact Bool.noConfusion ((h true).trans (h false).symm)
  · intro sep
    obtain ⟨x,h,_⟩ := missing sep false
    exact h rfl

-- A pair of mutual singletons separates the diagonal at every bound
-- but cannot separate the false predicate.
theorem diagonal_only : DiagonalSeparation (@Ne Bool) ∧ ¬Separation (@Ne Bool) := by
  constructor
  · exact fun a => ⟨a,fun _ => ⟨fun h => ⟨h,fun no => no rfl⟩,And.left⟩⟩
  · intro all
    obtain ⟨r,h⟩ := all false (fun _ => False)
    have opposite : (!r) ≠ r := by cases r <;> decide
    exact ((h _).mp opposite).2

namespace Four

-- Four objects represent all subsets of a two-element base.
abbrev Obj := Bool × Bool
def empty : Obj := (false,false)
def loop : Obj := (false,true)
def singleton : Obj := (true,false)
def pair : Obj := (true,true)

def belongs (x a : Obj) :=
  (x = empty ∧ a.1 = true) ∨ (x = loop ∧ a.2 = true)

theorem extensional : Extensional belongs := by
  intro a b same
  have x := same empty
  have y := same loop
  simp [belongs,empty,loop] at x y
  exact Prod.ext (by grind) (by grind)

theorem separation : Separation belongs := by
  classical
  intro a p
  refine ⟨(decide (a.1 = true ∧ p empty),decide (a.2 = true ∧ p loop)),?_⟩
  intro x
  simp only [belongs,decide_eq_true_eq]
  grind

theorem example_filter :
    belongs loop loop ∧ belongs empty pair ∧ belongs loop pair ∧
    Separates belongs pair (Diagonal belongs) singleton ∧
    ¬belongs singleton pair ∧ ¬belongs singleton singleton ∧
    ¬∃ a, Universal belongs a := by
  have h : Separates belongs pair (Diagonal belongs) singleton := by
    intro x
    simp only [Diagonal,belongs,empty,pair,singleton,loop]
    grind
  exact ⟨Or.inr ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,h,
    (outside h).2,(outside h).1,no_universal (fun a => separation a _)⟩

end Four
end Reconstruction

end Philosophy.Arguments.SelfMembership
end
