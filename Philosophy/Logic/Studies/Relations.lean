module

public import Init

/-!
# The calculus of binary relations

Burris and Legris, *The Algebra of Logic Tradition*, §§6 and 11, trace
composition and converse through De Morgan, Peirce and Tarski. See Peirce,
*Brief Description of the Algebra of Relatives* (1882), pp. 3–4, for the
converse of a product. We use the ordered-pair interpretation of Tarski,
*On the Calculus of Relations* (1941), pp. 75–76. The rotation of a forbidden
triangle below expresses one equivalence of XVI (p. 80) with pairs reoriented.

The proofs use individuals in the semantics. They establish laws of concrete
relations, leaving axiomatization and representation of abstract algebras open.
The transport diagram and the questions about it are our examples.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Relations

universe u

abbrev Rel (α : Type u) := α → α → Prop

variable {α : Type u}

def union (R S : Rel α) : Rel α := fun x y => R x y ∨ S x y
def inter (R S : Rel α) : Rel α := fun x y => R x y ∧ S x y
def compl (R : Rel α) : Rel α := fun x y => ¬ R x y
def converse (R : Rel α) : Rel α := fun y x => R x y

/-- Follow R first, then S, through a common intermediate point. -/
def comp (R S : Rel α) : Rel α := fun x z => ∃ y, R x y ∧ S y z

def Included (R S : Rel α) : Prop := ∀ x y, R x y → S x y
def Disjoint (R S : Rel α) : Prop := Included R (compl S)

theorem converse_comp (R S : Rel α) :
    converse (comp R S) = comp (converse S) (converse R) := by
  funext x z
  apply propext
  constructor <;> rintro ⟨y, h, k⟩ <;> exact ⟨y, k, h⟩

theorem comp_assoc (R S T : Rel α) : comp (comp R S) T = comp R (comp S T) := by
  funext x w
  apply propext
  constructor
  · rintro ⟨z, ⟨y, r, s⟩, t⟩
    exact ⟨y, r, z, s, t⟩
  · rintro ⟨y, r, z, s, t⟩
    exact ⟨z, ⟨y, r, s⟩, t⟩

theorem comp_union (R S T : Rel α) :
    comp R (union S T) = union (comp R S) (comp R T) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y, r, s | t⟩
    · exact .inl ⟨y, r, s⟩
    · exact .inr ⟨y, r, t⟩
  · rintro (⟨y, r, s⟩ | ⟨y, r, t⟩)
    · exact ⟨y, r, .inl s⟩
    · exact ⟨y, r, .inr t⟩

/-- Two separately available routes always have a common witness exactly
when the first leg offers at most one choice at every starting point. -/
theorem comp_inter_iff (R : Rel α) :
    (∀ S T, comp R (inter S T) = inter (comp R S) (comp R T)) ↔
    ∀ x y w, R x y → R x w → y = w := by
  constructor
  · intro distrib x y w ry rw
    have h : inter (comp R (fun v _ => v = y)) (comp R (fun v _ => v = w)) x x :=
      ⟨⟨y, ry, rfl⟩, ⟨w, rw, rfl⟩⟩
    rw [← distrib] at h
    obtain ⟨v, _, ey, ew⟩ := h
    exact ey.symm.trans ew
  · intro unique S T
    funext x z
    apply propext
    constructor
    · rintro ⟨y, r, s, t⟩
      exact ⟨⟨y, r, s⟩, ⟨y, r, t⟩⟩
    · rintro ⟨⟨y, ry, s⟩, ⟨w, rw, t⟩⟩
      cases unique x y w ry rw
      exact ⟨y, ry, s, t⟩

/-- Rotate a test for the absence of a triangle with edges Rxy, Syz, Txz. -/
theorem triangle (R S T : Rel α) :
    Disjoint (comp R S) T ↔ Disjoint S (comp (converse R) T) := by
  constructor
  · rintro h y z s ⟨x, r, t⟩
    exact h x z ⟨y, r, s⟩ t
  · rintro h x z ⟨y, r, s⟩ t
    exact h y z s ⟨x, r, t⟩

/-- Forbid a second leg if some first leg would lead to a forbidden pair. -/
def residual (R T : Rel α) : Rel α := compl (comp (converse R) (compl T))

/-- The residual is the greatest possible second leg under an end-to-end
constraint. The reverse implication uses classical double negation for T. -/
theorem comp_included_iff (R S T : Rel α) :
    Included (comp R S) T ↔ Included S (residual R T) := by
  change Included (comp R S) T ↔ Disjoint S (comp (converse R) (compl T))
  rw [← triangle]
  constructor
  · exact fun h x z path denied => denied (h x z path)
  · exact fun h x z path => Classical.byContradiction (h x z path)

/-!
In the diagram a bus goes from North to either hub and from South to Red.
Red has a train to Port. Blue has a ferry to Port.

    North ──┬─→ Red  ──train─→ Port
    South ──┘
    North ────→ Blue ──ferry─→ Port

The two occurrences of North denote the same starting point.
-/

inductive Site where
  | north | south | red | blue | port

open Site

def bus : Rel Site := fun x y =>
  (x = north ∧ (y = red ∨ y = blue)) ∨ (x = south ∧ y = red)

def train : Rel Site := fun y z => y = red ∧ z = port
def ferry : Rel Site := fun y z => y = blue ∧ z = port
def approved : Rel Site := fun x z => x = north ∧ z = port

/-- Trace South's connection backwards. Reversing each edge in the
original order cannot even get started from Port. -/
theorem return_route :
    comp (converse (union train ferry)) (converse bus) port south ∧
    ¬ comp (converse bus) (converse (union train ferry)) port south := by
  rw [← converse_comp, comp_union]
  constructor
  · exact Or.inl ⟨red, .inr ⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨y, h, _⟩
    simp [converse, bus] at h

/-- North reaches Port by either mode. Each mode needs its own hub. -/
theorem separate_hubs :
    inter (comp bus train) (comp bus ferry) north port ∧
    ¬ comp bus (inter train ferry) north port := by
  constructor
  · exact ⟨⟨red, .inl ⟨rfl, .inl rfl⟩, rfl, rfl⟩,
      ⟨blue, .inl ⟨rfl, .inr rfl⟩, rfl, rfl⟩⟩
  · rintro ⟨y, _, ⟨rfl, _⟩, h, _⟩
    cases h

/-- If only trips from North to Port are approved, the maximum usable
part of the offered network is precisely the ferry. Restricting to offered
legs removes irrelevant pairs whose start has no incoming bus. -/
theorem service_limit (S : Rel Site) (offered : Included S (union train ferry)) :
    Included (comp bus S) approved ↔ Included S ferry := by
  rw [comp_included_iff]
  constructor
  · intro safe y z service
    rcases offered y z service with ⟨rfl, rfl⟩ | water
    · exact False.elim (safe red port service
        ⟨south, .inr ⟨rfl, rfl⟩, fun h => by cases h.1⟩)
    · exact water
  · rintro only y z service ⟨x, arrival, denied⟩
    obtain ⟨rfl, rfl⟩ := only y z service
    rcases arrival with ⟨rfl, _⟩ | ⟨_, h⟩
    · exact denied ⟨rfl, rfl⟩
    · cases h

end Philosophy.Logic.Studies.Relations
end
