module

public import Philosophy.Arguments.Liar.Reconstruction
public import Philosophy.Logic.Bilateral.Examples

/-!
# Reading a truth graph in bilateral semantics

A formula in the Liar reconstruction has two sorts of leaves. A fact has a
fixed Boolean value. A truth atom gets its value from a table indexed by names.
We translate the two sorts to disjoint families of propositional atoms. No
recursion through the reference graph is required to translate a formula.

The graph still constrains which valuations count. Each name and its body
must have equal values, including the negative component. LP adds completeness
at every name. The correspondence below keeps the facts fixed throughout.

Turning arbitrary propositions into bits uses classical decidability in Lean.
The map back reads each bit as a proposition. Neither operation changes the
object-language standard for designation.

This is a semantic comparison of the two modules. It introduces no truth
predicate in the bilateral syntax. In the alias example, two names stand for
one another. Substituting designated material implications for graph
equations loses a consequence even with the same LP restriction.
-/

@[expose] public section
namespace Philosophy.Connections.Liar

open Philosophy.Arguments.Liar
open Philosophy.Arguments.Liar.Reconstruction
open Philosophy.Logic
open Philosophy.Logic.Bilateral (Evidence eval Holds Admissible)

variable {A N : Type}

noncomputable def bits (x : Value) : Evidence := by
  classical
  exact ⟨decide x.yes, decide x.no⟩

def value (e : Evidence) : Value := ⟨e.positive = true, e.negative = true⟩

@[simp] theorem value_bits (x : Value) : value (bits x) = x := by
  apply equal <;> simp [bits, value]

@[simp] theorem bits_value (e : Evidence) : bits (value e) = e := by
  rcases e with ⟨t, f⟩
  cases t <;> cases f <;> simp [bits, value]

theorem value_injective {e f : Evidence} (h : value e = value f) : e = f := by
  simpa only [bits_value] using congrArg bits h

theorem complete_iff (x : Value) : Complete x ↔ Bilateral.LP (bits x) := by
  simp [Complete, Bilateral.LP, bits]

theorem consistent_iff (x : Value) : Consistent x ↔ (bits x).Consistent := by
  simp [Consistent, Evidence.Consistent, bits]

def flatten : Formula A N → Bilateral.Formula (A ⊕ N)
  | .fact a => .atom (.inl a)
  | .truth i => .atom (.inr i)
  | .flip p => .neg (flatten p)
  | .both p q => .conj (flatten p) (flatten q)
  | .either p q => .disj (flatten p) (flatten q)

theorem flatten_mat (p q : Formula A N) :
    flatten (mat p q) = (flatten p).material (flatten q) := rfl

variable (facts : A → Bool) (d : Graph A N)

/-- Send the base facts to bivalent values and use the given table for names. -/
noncomputable def assignment (v : Table N) : A ⊕ N → Evidence
  | .inl a => Evidence.ofBool (facts a)
  | .inr i => bits (v i)

def table (ρ : A ⊕ N → Evidence) : Table N := fun i => value (ρ (.inr i))

def Agrees (ρ : A ⊕ N → Evidence) : Prop :=
  ∀ a, ρ (.inl a) = Evidence.ofBool (facts a)

@[simp] theorem table_assignment (v : Table N) : table (assignment facts v) = v := by
  funext i
  exact value_bits _

theorem assignment_table {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) :
    assignment facts (table ρ) = ρ := by
  funext x
  cases x with
  | inl i => exact (a i).symm
  | inr i => exact bits_value _

/-- Read both support components before imposing any graph equations. -/
theorem read_table {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) (p : Formula A N) :
    read facts (table ρ) p = value (eval ρ (flatten p)) := by
  induction p with
  | fact i =>
    rw [Reconstruction.read, flatten, eval, a i]
    cases facts i <;> apply equal <;> simp [value, Evidence.ofBool, pos, neg]
  | truth => rfl
  | flip p ih =>
    rw [Reconstruction.read, ih]
    rfl
  | both p q hp hq =>
    rw [Reconstruction.read, hp, hq]
    apply equal <;> simp [flatten, eval, value, meet, Evidence.conj]
  | either p q hp hq =>
    rw [Reconstruction.read, hp, hq]
    apply equal <;> simp [flatten, eval, value, join, Evidence.disj]

theorem eval_flatten (v : Table N) (p : Formula A N) :
    eval (assignment facts v) (flatten p) = bits (read facts v p) := by
  have a : Agrees facts (assignment facts v) := fun _ => rfl
  have t := read_table facts a p
  rw [table_assignment] at t
  rw [t, bits_value]

/-- A translated graph is satisfied at the level of values. -/
def Equations (ρ : A ⊕ N → Evidence) : Prop :=
  ∀ i, eval ρ (flatten (d i)) = ρ (.inr i)

def Solution (ρ : A ⊕ N → Evidence) : Prop :=
  Agrees facts ρ ∧ Equations d ρ ∧ Admissible Bilateral.LP ρ

theorem fixed_iff {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) :
    Fixed facts d (table ρ) ↔ Equations d ρ := by
  constructor
  · intro h i
    have t : read facts (table ρ) (d i) = value (ρ (.inr i)) := h i
    rw [read_table facts a] at t
    exact value_injective t
  intro h i
  unfold step
  rw [read_table facts a, h]
  rfl

theorem complete_names_iff {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) :
    (∀ i, Complete (table ρ i)) ↔ Admissible Bilateral.LP ρ := by
  refine ⟨fun h x => ?_, fun h i => h (.inr i)⟩
  cases x with
  | inl i =>
    rw [a i]
    cases facts i
    · exact .inr rfl
    exact .inl rfl
  | inr i => exact h i

/-- Completeness alone yields ordinary LP admissibility. The old LP
semantics additionally enforces the graph equations. -/
theorem lp_table_iff {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) :
    LP facts d (table ρ) ↔ Solution facts d ρ := by
  rw [LP, fixed_iff facts d a, complete_names_iff facts a]
  exact ⟨fun h => ⟨a, h⟩, And.right⟩

theorem lp_iff (v : Table N) :
    LP facts d v ↔ Solution facts d (assignment facts v) := by
  have h : Agrees facts (assignment facts v) := fun _ => rfl
  simpa only [table_assignment] using lp_table_iff facts d h

/-- For K3 the named values must instead avoid gluts. -/
theorem k3_iff {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) :
    K3 facts d (table ρ) ↔ Equations d ρ ∧ Admissible Evidence.Consistent ρ := by
  rw [K3, fixed_iff facts d a]
  apply and_congr_right
  intro _
  refine ⟨fun h x => ?_, fun h i => h (.inr i)⟩
  cases x with
  | inl i => exact ((Bilateral.bivalent_iff _).mp (by rw [a i]; rfl)).2
  | inr i => exact h i

theorem solution_exists : ∃ ρ, Solution facts d ρ :=
  ⟨_, (lp_iff facts d _).mp (existence facts d).2⟩

/-- The graph constraint is exactly invariance under simultaneous one-layer
expansion of every truth atom. -/
theorem equations_iff_transparent {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) :
    Equations d ρ ↔ ∀ p, eval ρ (flatten (expand d p)) = eval ρ (flatten p) := by
  rw [← fixed_iff facts d a, expand_iff]
  constructor
  · intro h p
    have t := h p
    rw [read_table facts a, read_table facts a] at t
    exact value_injective t
  intro h p
  rw [read_table facts a, read_table facts a, h]

theorem liar_value {ρ : A ⊕ N → Evidence} {i : N} (s : Solution facts d ρ)
    (h : d i = .flip (.truth i)) : ρ (.inr i) = Evidence.glut := by
  have t := s.2.1 i
  rw [h] at t
  exact (Bilateral.lp_liar_iff _ (s.2.2 (.inr i))).mp t.symm

/-- Every local negation fixed point extends to a solution of all the graph
equations with the given facts, if neither gaps nor gluts are excluded.
This is an extension for one specified name, with the other names left free. -/
theorem liar_extension_iff {i : N} (h : d i = .flip (.truth i)) (e : Evidence) :
    (∃ ρ, Agrees facts ρ ∧ Equations d ρ ∧ ρ (.inr i) = e) ↔ e = e.neg := by
  constructor
  · rintro ⟨ρ, _, t, rfl⟩
    have k := t i
    rw [h] at k
    exact k.symm
  intro k
  have f : value e = gap ∨ value e = glut := by
    rcases (Bilateral.neg_fixed_iff _).mp k with rfl | rfl
    · exact .inl (equal (by simp [value, Evidence.gap, gap]) (by simp [value, Evidence.gap, gap]))
    exact .inr (equal (by simp [value, Evidence.glut, glut]) (by simp [value, Evidence.glut, glut]))
  obtain ⟨v, t, eq⟩ := (four_valued_liar facts d h _).mpr f
  have a : Agrees facts (assignment facts v) := fun _ => rfl
  refine ⟨_, a, (fixed_iff facts d a).mp ?_, ?_⟩
  · rwa [table_assignment]
  change bits (v i) = e
  rw [eq, bits_value]

/-- Designated truth is preserved under the correspondence. -/
theorem holds_iff {ρ : A ⊕ N → Evidence} (a : Agrees facts ρ) (p : Formula A N) :
    Holds ρ (flatten p) ↔ (read facts (table ρ) p).yes := by
  rw [read_table facts a]
  exact Iff.rfl

/-- Semantic consequence for the original graph amounts to designated
consequence on just its translated solutions. The premises are unrestricted. -/
theorem consequence_iff (Γ : Formula A N → Prop) (p : Formula A N) :
    (∀ v, LP facts d v → (∀ q, Γ q → (read facts v q).yes) → (read facts v p).yes) ↔
    ∀ ρ, Solution facts d ρ → (∀ q, Γ q → Holds ρ (flatten q)) → Holds ρ (flatten p) := by
  constructor
  · intro h ρ s m
    exact (holds_iff facts s.1 _).mpr (h _ ((lp_table_iff facts d s.1).mpr s)
      (fun q t => (holds_iff facts s.1 q).mp (m q t)))
  intro h v t m
  have s := (lp_iff facts d v).mp t
  have transfer (q : Formula A N) :
      Holds (assignment facts v) (flatten q) ↔ (read facts v q).yes := by
    simpa only [table_assignment] using holds_iff facts s.1 q
  exact (transfer p).mp (h _ s (fun q k => (transfer q).mpr (m q k)))

/-- A derivation in the reconstruction gives semantic consequence on the
translated solutions, provided the unrestricted detachment rule is absent. -/
theorem derivation_sound {ρ : A ⊕ N → Evidence} (s : Solution facts d ρ)
    {Γ : List (Formula A N)} {p : Formula A N} (proof : Deriv d false Γ p)
    (premises : ∀ q ∈ Γ, Holds ρ (flatten q)) : Holds ρ (flatten p) :=
  (holds_iff facts s.1 _).mpr
    (sound_without_detach facts d ((lp_table_iff facts d s.1).mpr s) proof
      (fun q h => (holds_iff facts s.1 q).mp (premises q h)))

/-- Reinstating detachment lets Curry derive a false base fact. An LP
solution supplies a concrete bilateral countermodel to that step. -/
theorem curry_countermodel {i : N} {a : A} (h : d i = mat (.truth i) (.fact a))
    (f : facts a = false) :
    Deriv d true [] (.fact a) ∧
      ∃ ρ, Solution facts d ρ ∧
        Bilateral.Countermodel Bilateral.LP
          (Bilateral.pair (flatten (.truth i))
            (flatten (mat (.truth i) (.fact a)))) (flatten (.fact a)) ρ := by
  obtain ⟨ρ, s⟩ := solution_exists facts d
  obtain ⟨_, ht, hc, nh⟩ := material_failure facts d h f ((lp_table_iff facts d s.1).mpr s)
  exact ⟨curry d h, ρ, s, Bilateral.models_pair_iff.mpr
    ⟨s.2.2, (holds_iff facts s.1 _).mpr ht, (holds_iff facts s.1 _).mpr hc⟩,
    fun k => nh ((holds_iff facts s.1 _).mp k)⟩

/-- A weaker policy checks the two material implications only for designation. -/
def MaterialLinks (ρ : A ⊕ N → Evidence) : Prop :=
  ∀ i, Holds ρ ((flatten (.truth i)).material (flatten (d i))) ∧
    Holds ρ ((flatten (d i)).material (flatten (.truth i)))

theorem solution_material_links {ρ : A ⊕ N → Evidence} (s : Solution facts d ρ) :
    MaterialLinks d ρ := by
  intro i
  have h := s.2.2 (.inr i)
  rw [Bilateral.holds_material, Bilateral.holds_material]
  simp only [Holds, eval, flatten, s.2.1 i, Evidence.neg]
  exact ⟨Or.symm h, Or.symm h⟩

namespace Alias

/-- Two names refer to one another, with no additional restrictions on their
common value. A genuine solution can give both names the true-only value. -/
def graph : Graph Empty Bool := fun i => .truth (!i)

def name (i : Bool) : Bilateral.Formula (Empty ⊕ Bool) := .atom (.inr i)

theorem supported :
    ∃ ρ, Solution Empty.elim graph ρ ∧ Holds ρ (name false) ∧ Holds ρ (name true) :=
  ⟨fun _ => .trueOnly, ⟨(fun a => nomatch a), fun _ => rfl, fun _ => .inl rfl⟩, rfl, rfl⟩

theorem transfer {ρ : Empty ⊕ Bool → Evidence} (s : Solution Empty.elim graph ρ) :
    Holds ρ (name false) → Holds ρ (name true) := by
  have e : ρ (.inr true) = ρ (.inr false) := s.2.1 false
  change (ρ (.inr false)).positive = true → (ρ (.inr true)).positive = true
  rw [e]
  exact id

def split : Empty ⊕ Bool → Evidence
  | .inl a => nomatch a
  | .inr i => Bilateral.Counterexample.assignment i

/-- Both links are designated at a glut paired with a false-only value.
Thus the material policy loses a nonvacuous consequence of transparency. -/
theorem material_obstruction :
    Agrees Empty.elim split ∧ Admissible Bilateral.LP split ∧ MaterialLinks graph split ∧
      ¬Equations graph split ∧ Holds split (name false) ∧ ¬Holds split (name true) := by
  refine ⟨(fun a => nomatch a), ?_, ?_, ?_, rfl, Bool.false_ne_true⟩
  · rintro (a | i)
    · exact nomatch a
    exact Bilateral.Counterexample.admissible i
  · intro i
    cases i <;> exact ⟨rfl, rfl⟩
  intro h
  exact Bool.false_ne_true (congrArg Evidence.positive (h false))

end Alias

end Philosophy.Connections.Liar
end
