module

public import Std

/-!
# Putnam — Twin Earth

If two internally identical speakers use the word water for different liquids, can they still
share its meaning?
-/

@[expose] public section
namespace Philosophy.Arguments.TwinEarth

namespace Reconstruction

/- A centre records a speaker and environment. Each speaker deploys a
   narrow procedure on a candidate centre to identify a paradigm. The
   chemical classification need not be mentally represented. -/
structure Lexicon (C I S K W : Type) where
  inside : C → I
  find : I → C → S
  kind : S → K
  present : W → S → Prop

variable {C I S K W : Type}

def Fixes {A B : Type} (cue : C → A) (value : C → B) : Prop :=
  ∀ u v, cue u = cue v → value u = value v

def KnowsWhich {A B : Type} (cue : C → A) (value : C → B) (u : C) : Prop :=
  ∀ v, cue u = cue v → value u = value v

/-- A decoder needs a default only off the image. -/
theorem decoder_iff {A B : Type} (cue : C → A) (value : C → B) (defaultValue : B) :
    (∃ f : A → B, ∀ u, f (cue u) = value u) ↔ Fixes cue value := by
  classical
  constructor
  · rintro ⟨f, spec⟩ u v same
    exact (spec u).symm.trans ((congrArg f same).trans (spec v))
  · intro fixes
    refine ⟨fun i => if h : ∃ c, cue c = i then value h.choose else defaultValue, ?_⟩
    intro u
    have yes : ∃ c, cue c = cue u := ⟨u, rfl⟩
    simp only [dite_eq_left yes]
    exact fixes _ _ yes.choose_spec

/-- The cheapest information refinement in the partition order.
    Any successful refinement of the observations distinguishes at least
    as many pairs as observing the original cue together with the kind. -/
theorem least_enrichment {A B D : Type} (cue : C → A) (value : C → B) (richer : C → D) :
    Fixes richer (fun c => (cue c, value c)) ↔ Fixes richer cue ∧
      ∀ u, KnowsWhich richer value u := by
  constructor
  · intro fixes
    exact ⟨fun u v h => congrArg Prod.fst (fixes u v h),
      fun u v h => congrArg Prod.snd (fixes u v h)⟩
  · rintro ⟨old, new⟩ u v h
    exact Prod.ext (old u v h) (new u v h)

namespace Lexicon
variable (L : Lexicon C I S K W)

/-- Evaluate the same speaker's procedure under another hypothesis
    about actuality, then hold the selected kind fixed in the test world. -/
def primary (speaker actual : C) : K := L.kind (L.find (L.inside speaker) actual)
def anchor (u : C) : S := L.find (L.inside u) u
def reference (u : C) : K := L.kind (L.anchor u)
def matrix (speaker actual : C) (w : W) (s : S) : Prop :=
  L.present w s ∧ L.kind s = L.primary speaker actual
def wide (u : C) : W → S → Prop := L.matrix u u

theorem shared_primary {u v : C} (same : L.inside u = L.inside v) :
    L.primary u = L.primary v := by
  funext a
  simp only [primary, same]

theorem shared_matrix {u v : C} (same : L.inside u = L.inside v) :
    L.matrix u = L.matrix v := by
  funext a w s
  rw [matrix, matrix, L.shared_primary same]

theorem diagonal (u : C) : L.primary u u = L.reference u := rfl

/-- An explicit criterion for coextension in a given world. If the
    kinds differ, even one present specimen of either kind separates. -/
theorem extension_iff (u v : C) (w : W) :
    L.wide u w = L.wide v w ↔ L.reference u = L.reference v ∨
      ∀ s, L.present w s → L.kind s ≠ L.reference u ∧ L.kind s ≠ L.reference v := by
  constructor
  · intro eq
    by_cases same : L.reference u = L.reference v
    · exact .inl same
    right
    intro s existsHere
    constructor
    · intro label
      have yes : L.wide u w s := ⟨existsHere, label⟩
      rw [eq] at yes
      exact same (label.symm.trans yes.2)
    · intro label
      have yes : L.wide v w s := ⟨existsHere, label⟩
      rw [← eq] at yes
      exact same (Eq.trans (Eq.symm yes.2) label)
  · rintro (same | absent)
    · funext s
      change (L.present w s ∧ L.kind s = L.reference u) =
        (L.present w s ∧ L.kind s = L.reference v)
      rw [same]
    · funext s
      exact propext ⟨fun h => False.elim ((absent s h.1).1 h.2),
        fun h => False.elim ((absent s h.1).2 h.2)⟩

theorem row_iff (u v : C) (sample : ∃ w, L.present w (L.anchor u)) :
    L.wide u = L.wide v ↔ L.reference u = L.reference v := by
  constructor
  · intro h
    obtain ⟨w, here⟩ := sample
    rcases (L.extension_iff u v w).mp (congrFun h w) with eq | no
    · exact eq
    · exact False.elim ((no _ here).1 rfl)
  · intro h
    exact funext (fun w => (L.extension_iff u v w).mpr (.inl h))

/-- The two theses can be satisfied simultaneously by some account of
    meaning exactly when the actual reference is constant on mental fibres. -/
theorem both_theses (available : ∀ u, ∃ w, L.present w (L.anchor u)) :
    (∃ M : Type, ∃ meaning : C → M, Fixes L.inside meaning ∧ Fixes meaning L.wide) ↔
      Fixes L.inside L.reference := by
  constructor
  · rintro ⟨_, _, narrow, enough⟩ u v same
    exact (L.row_iff u v (available u)).mp (enough _ _ (narrow _ _ same))
  · intro h
    exact ⟨K, L.reference, h, fun u v eq => (L.row_iff u v (available u)).mpr eq⟩

theorem twin_earth {u v : C} (same : L.inside u = L.inside v)
    (micro : L.kind (L.find (L.inside u) u) ≠ L.kind (L.find (L.inside u) v))
    (here : ∃ w, L.present w (L.anchor u)) :
    L.primary u = L.primary v ∧ L.wide u ≠ L.wide v ∧
    ¬ KnowsWhich L.inside L.reference u ∧ ¬ KnowsWhich L.inside L.reference v ∧
    ∀ {M : Type} (meaning : C → M), Fixes L.inside meaning → ¬ Fixes meaning L.wide := by
  have distinct : L.reference u ≠ L.reference v := by
    change L.primary u u ≠ L.primary v v
    rw [← L.shared_primary same]
    exact micro
  have rows : L.wide u ≠ L.wide v := fun h => distinct ((L.row_iff u v here).mp h)
  exact ⟨L.shared_primary same, rows, fun h => distinct (h v same),
    fun h => distinct (h u same.symm).symm,
    fun _ narrow enough => rows (enough u v (narrow u v same))⟩

/-- An indexical reply keeps a shared semantic value and adds a parameter.
    The resulting evaluation still computes the actual truth conditions. -/
theorem contextual_reply :
    Fixes L.inside L.matrix ∧ (∀ u, L.matrix u u = L.wide u) :=
  ⟨fun _ _ same => L.shared_matrix same, fun _ => rfl⟩

/-- A functional classification identifying both microstructures can
    disagree about the sameness criterion while keeping the samples. -/
def coarsen {D : Type} (f : K → D) : Lexicon C I S D W :=
  ⟨L.inside, L.find, f ∘ L.kind, L.present⟩

theorem coarse_iff {D : Type} (f : K → D) (u v : C)
    (here : ∃ w, L.present w (L.anchor u)) :
    (L.coarsen f).wide u = (L.coarsen f).wide v ↔ f (L.reference u) = f (L.reference v) :=
  (L.coarsen f).row_iff u v here

end Lexicon

/- The two actual sites coexist in one world. The decoy is a bad
   ostensive sample. A second local stock and a reference stock agree. -/
inductive Place where | earth | twin deriving DecidableEq
inductive Fluid where | water | xyz | gin deriving DecidableEq
inductive Scene where | shared | dry
inductive Use where | defer | point

def localStock : Place → Fluid
  | .earth => .water
  | .twin => .xyz

def paradigm (first second standard : Fluid) : Fluid :=
  if first = second then first else standard

theorem rejects_outlier (x y : Fluid) :
    paradigm x y y = y ∧ paradigm y x y = y ∧ paradigm y y x = y := by
  unfold paradigm
  grind

def before : Lexicon Place Use Fluid Fluid Scene where
  inside := fun _ => .defer
  find := fun m u => match m with
    | .defer => paradigm .gin (localStock u) (localStock u)
    | .point => .gin
  kind := id
  present := fun w _ => w = .shared

theorem oscar :
    before.primary .earth = before.primary .twin ∧
    before.wide .earth .shared .water ∧ ¬ before.wide .twin .shared .water ∧
    before.wide .earth .dry = before.wide .twin .dry ∧
    ¬ (∃ M : Type, ∃ meaning : Place → M, Fixes before.inside meaning ∧
      Fixes meaning before.wide) := by
  refine ⟨before.shared_primary rfl, ⟨rfl, rfl⟩, fun h => Fluid.noConfusion h.2,
    (before.extension_iff _ _ _).mpr (.inr ?_), ?_⟩
  · intro _ h
    exact Scene.noConfusion h
  · rw [before.both_theses (fun _ => ⟨.shared, rfl⟩)]
    intro h
    have eq : Fluid.water = Fluid.xyz := h .earth .twin rfl
    exact Fluid.noConfusion eq

def waterRole : Fluid → Bool
  | .water | .xyz => true
  | .gin => false

theorem role_reply :
    (before.coarsen waterRole).wide .earth = (before.coarsen waterRole).wide .twin ∧
    ¬ (before.coarsen waterRole).wide .earth .shared .gin ∧
    ¬ Fixes before.inside before.reference := by
  refine ⟨(before.coarse_iff _ _ _ ⟨.shared, rfl⟩).mpr rfl,
    fun h => Bool.noConfusion h.2, fun fixes => ?_⟩
  have eq : Fluid.water = Fluid.xyz := fixes .earth .twin rfl
  exact Fluid.noConfusion eq

def assay (u : Place) := (before.inside u, localStock u)

theorem chemical_discovery :
    ¬ KnowsWhich before.inside before.reference .earth ∧
    ∀ u, KnowsWhich assay before.reference u := by
  constructor
  · intro kn
    have eq : Fluid.water = Fluid.xyz := kn .twin rfl
    exact Fluid.noConfusion eq
  · intro u v same
    have known : localStock u = localStock v := congrArg Prod.snd same
    change paradigm .gin (localStock u) (localStock u) =
      paradigm .gin (localStock v) (localStock v)
    rw [known]

/- A different source of dependence. Identical inventories supply both
   metals to both groups. Only deference to different standards changes. -/
inductive Metal where | aluminium | molybdenum deriving DecidableEq

def trade (policy : Use) : Lexicon Place Use Metal Metal Unit where
  inside := fun _ => policy
  find := fun f u => match f, u with
    | .defer, .twin => .molybdenum
    | _, _ => .aluminium
  kind := id
  present := fun _ _ => True

theorem deference :
    (trade .defer).inside .earth = (trade .defer).inside .twin ∧
    (∀ s, (trade .defer).present () s) ∧
    (trade .defer).wide .earth ≠ (trade .defer).wide .twin ∧
    (trade .point).wide .earth = (trade .point).wide .twin := by
  refine ⟨rfl, fun _ => True.intro, ?_, rfl⟩
  intro eq
  have bad : Metal.aluminium = Metal.molybdenum :=
    ((trade .defer).row_iff _ _ ⟨(), True.intro⟩).mp eq
  exact Metal.noConfusion bad

end Reconstruction

end Philosophy.Arguments.TwinEarth
end
