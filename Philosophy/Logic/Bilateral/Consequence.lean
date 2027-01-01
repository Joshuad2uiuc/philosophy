module

public import Philosophy.Logic.Bilateral.Semantics

/-!
# Designated consequence

Premises are arbitrary predicates on formulas. An inference preserves positive
support at every admissible assignment, including assignments where one of
the premises also has negative support. Model existence is a separate claim.

The same formulas serve in three comparisons. We can restrict the assignment
space, supply excluded middle on every atom as extra FDE premises, or translate
the bivalent fragment into ordinary Boolean evaluation.
-/

@[expose] public section
namespace Philosophy.Logic.Bilateral

universe u

abbrev Premises (α : Type u) := Formula α → Prop

variable {α : Type u}

/-- A reading of all the premises with the specified atomic values. -/
structure Models (D : Evidence → Prop) (Γ : Premises α) (v : α → Evidence) : Prop where
  admissible : Admissible D v
  holds : ∀ p, Γ p → Holds v p

def Satisfiable (D : Evidence → Prop) (Γ : Premises α) : Prop :=
  ∃ v, Models D Γ v

def Entails (D : Evidence → Prop) (Γ : Premises α) (p : Formula α) : Prop :=
  ∀ v, Models D Γ v → Holds v p

def Valid (D : Evidence → Prop) (p : Formula α) : Prop :=
  Entails D (fun _ => False) p

/-- Record a particular valuation to make counterexample reuse explicit. -/
structure Countermodel (D : Evidence → Prop) (Γ : Premises α)
    (p : Formula α) (v : α → Evidence) : Prop where
  models : Models D Γ v
  fails : ¬Holds v p

variable {D E : Evidence → Prop} {Γ Δ : Premises α} {p q : Formula α} {v : α → Evidence}

theorem Countermodel.not_entails (c : Countermodel D Γ p v) : ¬Entails D Γ p :=
  fun h => c.fails (h v c.models)

theorem Countermodel.satisfiable (c : Countermodel D Γ p v) : Satisfiable D Γ :=
  ⟨v, c.models⟩

theorem valid_iff : Valid D p ↔ ∀ v, Admissible D v → Holds v p :=
  ⟨fun h v a => h v ⟨a, fun _ f => f.elim⟩, fun h v m => h v m.admissible⟩

theorem of_premise (h : Γ p) : Entails D Γ p :=
  fun _ m => m.holds p h

theorem Entails.weaken (h : Entails D Γ p) (sub : ∀ a, Γ a → Δ a) : Entails D Δ p :=
  fun v m => h v ⟨m.admissible, fun a ha => m.holds a (sub a ha)⟩

theorem Entails.restrict (h : Entails D Γ p) (sub : ∀ e, E e → D e) : Entails E Γ p :=
  fun v m => h v ⟨fun a => sub _ (m.admissible a), m.holds⟩

theorem Entails.cut (h : Entails D Γ p)
    (step : Entails D (fun a => a = p ∨ Γ a) q) : Entails D Γ q := by
  intro v m
  refine step v ⟨m.admissible, ?_⟩
  rintro a (rfl | ha)
  · exact h _ m
  exact m.holds _ ha

theorem Entails.adjoin (a : Entails D Γ p) (b : Entails D Γ q) :
    Entails D Γ (.conj p q) :=
  fun v m => (holds_conj ..).mpr ⟨a v m, b v m⟩

theorem entails_conj_iff : Entails D Γ (.conj p q) ↔ Entails D Γ p ∧ Entails D Γ q :=
  ⟨fun h => ⟨fun v m => ((holds_conj ..).mp (h v m)).1,
    fun v m => ((holds_conj ..).mp (h v m)).2⟩, fun h => h.1.adjoin h.2⟩

theorem fde_to_lp (h : Entails FDE Γ p) : Entails LP Γ p :=
  h.restrict fun _ _ => trivial

theorem lp_to_classical (h : Entails LP Γ p) : Entails Bivalent Γ p :=
  h.restrict fun e he => ((bivalent_iff e).mp he).1

theorem lp_excluded_middle (a : Formula α) : Valid LP (.disj a a.neg) :=
  valid_iff.mpr fun w h => (holds_disj ..).mpr (eval_lp w a h)

def withAtomicEM (Γ : Premises α) : Premises α :=
  fun p => Γ p ∨ ∃ a : α, p = .disj (.atom a) (.neg (.atom a))

theorem models_lp_iff : Models LP Γ v ↔ Models FDE (withAtomicEM Γ) v := by
  constructor
  · intro m
    refine ⟨fun _ => trivial, ?_⟩
    rintro a (ha | ⟨i, rfl⟩)
    · exact m.holds a ha
    exact valid_iff.mp (lp_excluded_middle _) _ m.admissible
  intro m
  exact ⟨fun i => (holds_disj v (.atom i) (.neg (.atom i))).mp
    (m.holds _ (.inr ⟨i, rfl⟩)), fun a ha => m.holds a (.inl ha)⟩

/-- Gap exclusion can be stated entirely with additional object-language premises. -/
theorem lp_iff_fde_with_excluded_middle :
    Entails LP Γ p ↔ Entails FDE (withAtomicEM Γ) p :=
  ⟨fun h w m => h w (models_lp_iff.mpr m), fun h w m => h w (models_lp_iff.mp m)⟩

def BooleanEntails (Γ : Premises α) (p : Formula α) : Prop :=
  ∀ b : α → Bool, (∀ a, Γ a → boolean b a = true) → boolean b p = true

theorem holds_of_bool (b : α → Bool) (a : Formula α) :
    Holds (Evidence.ofBool ∘ b) a ↔ boolean b a = true := by
  unfold Holds
  rw [eval_of_bool]
  exact Iff.rfl

/-- Restricting assignments to bivalent inputs recovers classical consequence
for the entire propositional fragment, even with infinitely many premises. -/
theorem classical_iff_boolean : Entails Bivalent Γ p ↔ BooleanEntails Γ p := by
  constructor
  · intro h b m
    exact (holds_of_bool ..).mp (h _ ⟨fun _ => rfl,
      fun a ha => (holds_of_bool ..).mpr (m a ha)⟩)
  intro h w m
  rw [bivalent_assignment w m.admissible, holds_of_bool]
  apply h
  intro a ha
  have k := m.holds a ha
  rwa [bivalent_assignment w m.admissible, holds_of_bool] at k

/-- The two-premise context, allowing repeated formulas. -/
def pair (a b : Formula α) : Premises α := fun c => c = a ∨ c = b

theorem models_pair_iff {r : Formula α} :
    Models D (pair p r) v ↔ Admissible D v ∧ Holds v p ∧ Holds v r := by
  refine ⟨fun m => ⟨m.admissible, m.holds _ (.inl rfl), m.holds _ (.inr rfl)⟩, ?_⟩
  rintro ⟨a, b, c⟩
  refine ⟨a, ?_⟩
  rintro _ (rfl | rfl)
  · exact b
  exact c

/-- The rule is sound at a particular evaluation if its antecedent is consistent.
No assumption about gaps or unrelated atoms is needed. -/
theorem detach_of_consistent (h : (eval v p).Consistent) (a : Holds v p)
    (b : Holds v (p.material q)) : Holds v q :=
  ((holds_material ..).mp b).resolve_left (fun k => h ⟨a, k⟩)

theorem classical_material_detachment (a b : Formula α) :
    Entails Bivalent (pair a (a.material b)) b := by
  intro w m
  obtain ⟨d, x, y⟩ := models_pair_iff.mp m
  exact detach_of_consistent ((bivalent_iff _).mp (eval_bivalent w a d)).2 x y

/-- Both two-premise sequents fail at exactly the same assignments.
This is special to the material abbreviation and positive designation. -/
theorem material_countermodel_iff :
    Countermodel D (pair p (p.material q)) q v ↔ Countermodel D (pair p p.neg) q v := by
  constructor
  · intro c
    obtain ⟨a, b, t⟩ := models_pair_iff.mp c.models
    exact ⟨models_pair_iff.mpr ⟨a, b, ((holds_material ..).mp t).resolve_right c.fails⟩,
      c.fails⟩
  intro c
  obtain ⟨a, b, t⟩ := models_pair_iff.mp c.models
  exact ⟨models_pair_iff.mpr ⟨a, b, (holds_material ..).mpr (.inl t)⟩, c.fails⟩

theorem material_detachment_iff_explosion :
    Entails D (pair p (p.material q)) q ↔ Entails D (pair p p.neg) q := by
  constructor
  · intro h w m
    obtain ⟨a, b, t⟩ := models_pair_iff.mp m
    exact h w (models_pair_iff.mpr ⟨a, b, (holds_material ..).mpr (.inl t)⟩)
  intro h w m
  obtain ⟨a, b, t⟩ := models_pair_iff.mp m
  exact ((holds_material ..).mp t).elim
    (fun k => h w (models_pair_iff.mpr ⟨a, b, k⟩)) id

theorem classical_explosion (a b : Formula α) : Entails Bivalent (pair a a.neg) b :=
  material_detachment_iff_explosion.mp (classical_material_detachment a b)

end Philosophy.Logic.Bilateral
end
