module

public import Std

/-!
# Russell — Definite descriptions

When France has no king, what does denying that its king is bald commit a speaker to?
-/

@[expose] public section
namespace Philosophy.Arguments.DefiniteDescriptions

/-! Descriptions as quantifiers with an explicit scope. No default king. -/
namespace Reconstruction

variable {D I W : Type}

def sole (F : D → Prop) (x : D) := F x ∧ ∀ y, F y → y = x
def unique (F : D → Prop) := ∃ x, sole F x
def theF (F G : D → Prop) := ∃ x, sole F x ∧ G x

theorem eliminate (F G : D → Prop) :
    theF F G ↔ ∃ x, F x ∧ (∀ y, F y → y = x) ∧ G x := by
  exact ⟨fun ⟨x, h, g⟩ => ⟨x, h.1, h.2, g⟩, fun ⟨x, f, u, g⟩ => ⟨x, ⟨f, u⟩, g⟩⟩

theorem substitute {F : D → Prop} {a : D} (u : sole F a) (G : D → Prop) :
    theF F G ↔ G a := by
  constructor
  · rintro ⟨x, h, yes⟩
    exact u.2 x h.1 ▸ yes
  · exact fun h => ⟨a, u, h⟩

theorem fails {F : D → Prop} (u : ¬ unique F) (G : D → Prop) : ¬ theF F G :=
  fun ⟨x, h, _⟩ => u ⟨x, h⟩

theorem characterization (F : D → Prop) (a : D) :
    (∀ G, theF F G ↔ G a) ↔ sole F a := by
  constructor
  · intro all
    obtain ⟨x, h, eq⟩ := (all (fun x => x = a)).mpr rfl
    exact eq ▸ h
  · exact substitute

/-- Exactly which truth-functional operators commute with a description?
    On reference failure, the operator must preserve falsity. -/
theorem scope_criterion (F G : D → Prop) (op : Prop → Prop) :
    (op (theF F G) ↔ theF F (fun x => op (G x))) ↔ unique F ∨ ¬ op False := by
  by_cases u : unique F
  · obtain ⟨a, ha⟩ := u
    rw [substitute ha G, substitute ha]
    exact ⟨fun _ => .inl ⟨a, ha⟩, fun _ => Iff.rfl⟩
  · have neg := fails u (fun x => op (G x))
    have eq : theF F G = False := propext ⟨fails u G, False.elim⟩
    rw [eq]
    exact ⟨fun h => .inr (fun z => neg (h.mp z)), fun h =>
      ⟨fun z => False.elim (h.elim u (fun n => n z)), fun z => False.elim (neg z)⟩⟩

theorem denial (F G : D → Prop) :
    ¬ theF F G ↔ ¬ unique F ∨ theF F (fun x => ¬ G x) := by
  by_cases u : unique F
  · obtain ⟨a, ha⟩ := u
    rw [substitute ha, substitute ha]
    exact ⟨Or.inr, fun h => h.elim (fun n => False.elim (n ⟨a, ha⟩)) id⟩
  · exact ⟨fun _ => .inl u, fun _ => fails u G⟩

theorem negation_scopes (F G : D → Prop) :
    (¬ theF F G ↔ theF F (fun x => ¬ G x)) ↔ unique F := by
  rw [scope_criterion F G Not]
  exact ⟨fun h => h.elim id (fun n => False.elim (n id)), Or.inl⟩

/-! A partial alternative. Indices label complete atomic predications.
    Partial negation preserves a gap. Partial conjunction lets a false
    conjunct decide the whole, even in the presence of another gap. -/
noncomputable def bit (p : Prop) : Bool := by
  classical
  exact if p then true else false

theorem bit_true (p : Prop) : bit p = true ↔ p := by
  classical
  simp [bit]

theorem bit_false (p : Prop) : bit p = false ↔ ¬ p := by
  classical
  simp [bit]

noncomputable def presuppose (F G : D → Prop) : Option Bool := by
  classical
  exact if unique F then some (bit (theF F G)) else none

theorem partial_read (F G : D → Prop) :
    (presuppose F G = some true ↔ theF F G) ∧
    (presuppose F G = some false ↔ theF F (fun x => ¬ G x)) ∧
    (presuppose F G = none ↔ ¬ unique F) := by
  classical
  by_cases u : unique F
  · simp [presuppose, u, bit_true, bit_false, (negation_scopes F G).mpr u]
  · simp [presuppose, u, fails u]

inductive Expr (I : Type) where
  | atom (i : I)
  | deny (p : Expr I)
  | both (p q : Expr I)

def neg : Option Bool → Option Bool := Option.map Bool.not

def conj : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def partialVal (v : I → Option Bool) : Expr I → Option Bool
  | .atom i => v i
  | .deny p => neg (partialVal v p)
  | .both p q => conj (partialVal v p) (partialVal v q)

def value (f : I → Bool) : Expr I → Bool
  | .atom i => f i
  | .deny p => !(value f p)
  | .both p q => value f p && value f q

def allows (a : Option Bool) (x : Bool) := a = none ∨ a = some x
def Extends (v : I → Option Bool) (f : I → Bool) := ∀ i, allows (v i) (f i)

/-- Each *occurrence* of a gap may be filled independently, including
    repeated occurrences of one atom. -/
def possible (v : I → Option Bool) : Expr I → Bool → Prop
  | .atom i, b => allows (v i) b
  | .deny p, b => possible v p (!b)
  | .both p q, b => ∃ x y, possible v p x ∧ possible v q y ∧ (x && y) = b

theorem neg_table (a : Option Bool) (b : Bool) :
    allows a (!b) ↔ allows (neg a) b := by
  match a with
  | none => cases b <;> simp [neg, allows]
  | some x => cases x <;> cases b <;> simp [neg, allows]

theorem and_table (a c : Option Bool) (b : Bool) :
    (∃ x y, allows a x ∧ allows c y ∧ (x && y) = b) ↔ allows (conj a c) b := by
  cases a with
  | none =>
    cases c with
    | none => cases b <;> simp [allows, conj]
    | some z => cases z <;> cases b <;> simp [allows, conj]
  | some x =>
    cases c with
    | none => cases x <;> cases b <;> simp [allows, conj]
    | some z => cases x <;> cases z <;> cases b <;> simp [allows, conj]

theorem independent (v : I → Option Bool) (p : Expr I) (b : Bool) :
    possible v p b ↔ allows (partialVal v p) b := by
  induction p generalizing b with
  | atom _ => rfl
  | deny p ih => rw [possible, ih, partialVal, neg_table]
  | both p q hp hq =>
    simp only [possible, partialVal, hp, hq]
    exact and_table _ _ _

theorem consistent_filling {v : I → Option Bool} {f : I → Bool}
    (e : Extends v f) (p : Expr I) : possible v p (value f p) := by
  induction p with
  | atom i => exact e i
  | deny p h => rw [possible, value, Bool.not_not]; exact h
  | both p q hp hq => exact ⟨_, _, hp, hq, rfl⟩

theorem fixed_verdict {v : I → Option Bool} {f : I → Bool} (e : Extends v f)
    {p : Expr I} {b : Bool} (h : partialVal v p = some b) : value f p = b := by
  have choice := (independent v p _).mp (consistent_filling e p)
  rw [h] at choice
  exact choice.elim (by intro impossible; contradiction) (fun eq => (Option.some.inj eq).symm)

/-- Give each description local scope at its atom for Russell's reading.
    With this scope policy, every definite partial verdict agrees. -/
theorem agreement (F G : I → D → Prop) (p : Expr I) (b : Bool)
    (h : partialVal (fun i => presuppose (F i) (G i)) p = some b) :
    value (fun i => bit (theF (F i) (G i))) p = b := by
  apply fixed_verdict _ h
  intro i
  classical
  by_cases u : unique (F i) <;> simp [presuppose, allows, u]

def excluded (p : Expr I) : Expr I := .deny (.both p (.deny p))

/-- Supervaluating with a *single* choice per atom can settle more. -/
theorem repeated_gap {v : I → Option Bool} {i : I} (h : v i = none) :
    partialVal v (excluded (.atom i)) = none ∧
    possible v (excluded (.atom i)) false ∧
    (∀ f : I → Bool, value f (excluded (.atom i)) = true) := by
  have gap : partialVal v (excluded (.atom i)) = none := by
    simp [excluded, partialVal, h, neg, conj]
  refine ⟨gap, (independent _ _ _).mpr (.inl gap), ?_⟩
  intro f
  simp [value, excluded]

theorem blocked (v : I → Option Bool) {i j : I} (h : v i = some false) (g : v j = none) :
    partialVal v (.both (.atom i) (.atom j)) = some false := by
  rw [partialVal, partialVal, partialVal, h, g]
  rfl

def absent (_ : Bool) := False
def several (_ : Bool) := True
def bald (x : Bool) := x = true

theorem kings :
    ¬ theF absent bald ∧ ¬ theF absent (fun x => ¬ bald x) ∧
    presuppose absent bald = none ∧ neg (presuppose absent bald) = none ∧
    (∃ x, several x ∧ bald x) ∧ (∃ x, several x ∧ ¬ bald x) ∧
    ¬ theF several bald ∧ ¬ theF several (fun x => ¬ bald x) ∧
    presuppose several bald = none := by
  have empty : ¬ unique absent := fun ⟨_, h⟩ => h.1
  have many : ¬ unique several := by
    rintro ⟨x, h⟩
    have clash := (h.2 true trivial).trans (h.2 false trivial).symm
    contradiction
  have g := (partial_read absent bald).2.2.mpr empty
  exact ⟨fails empty _, fails empty _, g, by rw [g]; rfl,
    ⟨true, trivial, rfl⟩, ⟨false, trivial, by simp [bald]⟩,
    fails many _, fails many _, (partial_read several bald).2.2.mpr many⟩

/-! George IV and the author of Waverley. Use open questions to
    isolate a scope effect without postulating anyone's desires. -/
def openIssue (live Q : W → Prop) :=
  (∃ w, live w ∧ Q w) ∧ (∃ w, live w ∧ ¬ Q w)

def inside (live : W → Prop) (writes : W → D → Prop) (scott : D) :=
  openIssue live (fun w => theF (writes w) (fun x => x = scott))

def outside (live : W → Prop) (writes : W → D → Prop) (real : W)
    (seen : W → D → D) (scott : D) :=
  theF (writes real) (fun x => openIssue live (fun w => seen w x = scott))

theorem authorship (live : W → Prop) (writes : W → D → Prop)
    {real : W} {scott : D} (here : live real) (h : sole (writes real) scott) :
    (inside live writes scott ↔ ∃ w, live w ∧ ¬ sole (writes w) scott) ∧
    ¬ outside live writes real (fun _ => id) scott := by
  have one (w : W) : theF (writes w) (fun x => x = scott) ↔ sole (writes w) scott :=
    ⟨fun ⟨_, u, e⟩ => e ▸ u, fun u => ⟨_, u, rfl⟩⟩
  constructor
  · constructor
    · rintro ⟨_, w, lw, no⟩
      exact ⟨w, lw, fun u => no ((one w).mpr u)⟩
    · rintro ⟨w, lw, no⟩
      exact ⟨⟨real, here, (one real).mpr h⟩, w, lw, fun yes => no ((one w).mp yes)⟩
  · intro q
    obtain ⟨_, _, _, no⟩ := (substitute h _).mp q
    exact no rfl

theorem george :
    inside (fun _ => True) (fun w x : Bool => x = w) true ∧
    ¬ outside (fun _ => True) (fun w x : Bool => x = w) true (fun _ => id) true ∧
    outside (fun _ => True) (fun w x : Bool => x = w) true
      (fun w x => if w then x else !x) true := by
  have author : sole (fun x : Bool => x = true) true := ⟨rfl, fun _ => id⟩
  have test := authorship (fun _ => True) (fun w x : Bool => x = w)
    (real := true) (scott := true) trivial author
  refine ⟨test.1.mpr ⟨false, trivial, fun h => ?_⟩, test.2, ?_⟩
  · exact Bool.noConfusion (show true = false from h.1)
  · exact ⟨true, author, ⟨true, trivial, rfl⟩, false, trivial,
      fun h => Bool.noConfusion (show false = true from h)⟩

end Reconstruction

end Philosophy.Arguments.DefiniteDescriptions
end
