module

public import Philosophy.Logic.Relational

/-!
# Accessibility, names and two independent moves

The box and diamond clauses follow James Garson, *Modal Logic*, §§2, 6–7.
A proposition is a predicate on worlds. Quantifying over all such predicates
lets a converse proof choose a valuation that detects a missing edge.

The hybrid examples use Torben Braüner, *Hybrid Logic*, §2. The product
examples use Sonja Smets and Fernando Velázquez-Quesada, *Philosophical
Aspects of Multi-Modal Logic*, §3.2. All three entries are in the Stanford
Encyclopedia of Philosophy. The small counterframes are worked examples.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Modal

abbrev Frame (W : Type) := W → W → Prop
variable {W V : Type}

def box (r : Frame W) (p : W → Prop) (x : W) := Relational.box r p x

def dia (r : Frame W) (p : W → Prop) (x : W) := Relational.dia r p x

def valid (p : W → Prop) := ∀ x, p x

theorem necessitation (r : Frame W) {p : W → Prop} (h : valid p) :
    valid (box r p) := fun _ y _ => h y

theorem distribution (r : Frame W) (p q : W → Prop) :
    valid (fun x => box r (fun y => p y → q y) x → box r p x → box r q x) :=
  fun _ f a y e => f y e (a y e)

def Serial (r : Frame W) := ∀ x, ∃ y, r x y
def Reflexive (r : Frame W) := ∀ x, r x x
def Symmetric (r : Frame W) := ∀ x y, r x y → r y x
def Transitive (r : Frame W) := ∀ x y z, r x y → r y z → r x z
def Euclidean (r : Frame W) := ∀ x y z, r x y → r x z → r y z

/-- D rules out a world where every box is true by default. -/
theorem d_iff (r : Frame W) :
    (∀ p x, box r p x → dia r p x) ↔ Serial r := by
  constructor
  · intro h x
    obtain ⟨y, e, _⟩ := h (fun _ => True) x (fun _ _ => trivial)
    exact ⟨y, e⟩
  · intro h p x a
    obtain ⟨y, e⟩ := h x
    exact ⟨y, e, a y e⟩

/-- T, also called M. Use the successors of x as the test proposition. -/
theorem t_iff (r : Frame W) :
    (∀ p x, box r p x → p x) ↔ Reflexive r :=
  ⟨fun h x => h (r x) x (fun _ e => e), fun h _ x a => a x (h x)⟩

theorem b_iff (r : Frame W) :
    (∀ p : W → Prop, ∀ x, p x → box r (dia r p) x) ↔ Symmetric r := by
  constructor
  · intro h x y e
    obtain ⟨z, a, rfl⟩ := h (fun z => z = x) x rfl y e
    exact a
  · exact fun h _ x a y e => ⟨x, h x y e, a⟩

theorem four_iff (r : Frame W) :
    (∀ p x, box r p x → box r (box r p) x) ↔ Transitive r :=
  ⟨fun h x y z e f => h (r x) x (fun _ a => a) y e z f,
   fun h _ x a y e z f => a z (h x y z e f)⟩

theorem five_iff (r : Frame W) :
    (∀ p x, dia r p x → box r (dia r p) x) ↔ Euclidean r := by
  constructor
  · intro h x y z e f
    obtain ⟨w, a, rfl⟩ := h (fun w => w = z) x ⟨z, f, rfl⟩ y e
    exact a
  · rintro h _ x ⟨z, f, a⟩ y e
    exact ⟨z, h x y z e f, a⟩

/-- Adding T and 5 to K selects exactly equivalence frames. -/
theorem s5_iff (r : Frame W) :
    ((∀ p x, box r p x → p x) ∧ (∀ p x, dia r p x → box r (dia r p) x)) ↔
      Reflexive r ∧ Symmetric r ∧ Transitive r := by
  rw [t_iff, five_iff]
  constructor
  · rintro ⟨t, e⟩
    have s : Symmetric r := fun x y a => e x y x a (t x)
    exact ⟨t, s, fun x y z a b => e y x z (s x y a) b⟩
  · rintro ⟨t, s, f⟩
    exact ⟨t, fun x y z a b => f y x z (s x y a) b⟩

def cycle (x y : Bool) := y = !x

/-- Switching between two sites always gives an exit, but loses T. -/
theorem switch_frame :
    (∀ p x, box cycle p x → dia cycle p x) ∧
    box cycle (· = true) false ∧ ¬(∀ p x, box cycle p x → p x) := by
  have a : box cycle (· = true) false := fun _ e => e
  exact ⟨(d_iff cycle).mpr (fun x => ⟨!x, rfl⟩), a,
    fun h => Bool.false_ne_true (h (· = true) false a)⟩

/-- On a one-way street with waiting allowed, a return trip may cease to be possible. -/
def street (x y : Bool) := x = false ∨ y = true

theorem s4_without_five :
    Reflexive street ∧ Transitive street ∧ dia street (· = false) false ∧
    ¬ box street (dia street (· = false)) false := by
  refine ⟨?_, ?_, ⟨false, Or.inl rfl, rfl⟩, ?_⟩
  · intro x
    cases x <;> simp [street]
  · intro x y z h k
    unfold street at *
    grind
  · intro h
    obtain ⟨y, e, rfl⟩ := h true (Or.inr rfl)
    simp [street] at e

/-! ## Hybrid logic

A free name denotes a world. The binder passes the current world to its body,
so nested references to that world survive a modal step.
-/

def nominal (i : W) (x : W) := x = i
def jump (i : W) (p : W → Prop) (_ : W) := p i
def remember (body : W → W → Prop) (x : W) := body x x

/-- A named edge and a fact at its destination give a possibility at its source. -/
theorem named_step (r : Frame W) (i j : W) (p : W → Prop) (x : W)
    (h : jump i (dia r (nominal j)) x) (a : jump j p x) :
    jump i (dia r p) x := by
  obtain ⟨y, e, b⟩ := h
  change y = j at b
  exact ⟨j, b ▸ e, a⟩

/-- Replacing a fact at j by a box at j needs a loop at each possible destination. -/
theorem destination_iff (r : Frame W) :
    (∀ i j x p, jump i (dia r (nominal j)) x → jump j (box r p) x →
      jump i (dia r (fun y => nominal j y ∧ p y)) x) ↔ (∀ i j, r i j → r j j) := by
  constructor
  · intro h i j e
    obtain ⟨y, _, same, t⟩ := h i j i (r j) ⟨j, e, rfl⟩ (fun _ a => a)
    change y = j at same
    exact same ▸ t
  · intro h i j x p edge a
    obtain ⟨y, e, b⟩ := edge
    change y = j at b
    exact ⟨j, b ▸ e, rfl, a j (h i j (b ▸ e))⟩

/-- At each world, bind its name and require every successor to differ from it. -/
theorem no_loop_iff (r : Frame W) :
    valid (remember fun i => box r (fun y => ¬nominal i y)) ↔ ∀ x, ¬r x x :=
  ⟨fun h x e => h x x e rfl, fun h x y e same => h x ((show y = x from same) ▸ e)⟩

/-- Ordinary formulas have propositional letters but no names or binders. -/
inductive Basic where
  | atom (i : Nat)
  | neg (a : Basic)
  | conj (a b : Basic)
  | box (a : Basic)
  | dia (a : Basic)

def eval (r : Frame W) (v : Nat → W → Prop) : Basic → W → Prop
  | .atom i => v i
  | .neg a => fun x => ¬eval r v a x
  | .conj a b => fun x => eval r v a x ∧ eval r v b x
  | .box a => box r (eval r v a)
  | .dia a => dia r (eval r v a)

def frameValid (r : Frame W) (a : Basic) := ∀ v, valid (eval r v a)

def loop (_ _ : Unit) := True

/-- Copy a one-world valuation to both points of a cycle. No ordinary
formula sees the difference between staying put and changing points. -/
theorem copy (v : Nat → Unit → Prop) (a : Basic) (x : Bool) :
    eval cycle (fun i _ => v i ()) a x ↔ eval loop v a () := by
  induction a generalizing x with
  | atom => exact Iff.rfl
  | neg a ih => exact not_congr (ih x)
  | conj a b ih jh => exact and_congr (ih x) (jh x)
  | box a ih =>
    exact ⟨fun h _ _ => (ih (!x)).mp (h (!x) rfl),
           fun h y _ => (ih y).mpr (h () trivial)⟩
  | dia a ih =>
    constructor
    · rintro ⟨y, _, hy⟩
      exact ⟨(), trivial, (ih y).mp hy⟩
    · rintro ⟨⟨⟩, _, hy⟩
      exact ⟨!x, rfl, (ih (!x)).mpr hy⟩

/-- Frame validity transfers from the cycle to the loop for all ordinary
formulas. The hybrid test for irreflexivity breaks that transfer. -/
theorem hybrid_separation :
    (∀ a, frameValid cycle a → frameValid loop a) ∧
    valid (remember fun i => box cycle (fun y => ¬nominal i y)) ∧
    ¬valid (remember fun i => box loop (fun y => ¬nominal i y)) := by
  refine ⟨fun a h v _ => (copy v a false).mp (h _ false), (no_loop_iff cycle).mpr ?_,
    fun h => (no_loop_iff loop).mp h () trivial⟩
  intro x
  cases x <;> simp [cycle]

/-! ## Two modalities

Commutation compares endpoints of paths. The Church–Rosser law asks
whether two particular moves from the same source can be completed to
a square. Products guarantee both properties without conditions on the factors.
-/

def Commute (r s : Frame W) :=
  ∀ p x, dia r (dia s p) x ↔ dia s (dia r p) x

def ChurchRosser (r s : Frame W) :=
  ∀ p x, dia r (box s p) x → box s (dia r p) x

theorem church_rosser_iff (r s : Frame W) :
    ChurchRosser r s ↔ ∀ x y z, r x y → s x z → ∃ t, s y t ∧ r z t := by
  constructor
  · intro h x y z e f
    obtain ⟨t, a, b⟩ := h (s y) x ⟨y, e, fun _ a => a⟩ z f
    exact ⟨t, b, a⟩
  · rintro h p x ⟨y, e, a⟩ z f
    obtain ⟨t, b, c⟩ := h x y z e f
    exact ⟨t, c, a t b⟩

def horizontal (r : Frame W) : Frame (W × V) :=
  fun x y => r x.1 y.1 ∧ x.2 = y.2

def vertical (s : Frame V) : Frame (W × V) :=
  fun x y => x.1 = y.1 ∧ s x.2 y.2

theorem product_laws (r : Frame W) (s : Frame V) :
    Commute (horizontal r) (vertical s) ∧ ChurchRosser (horizontal r) (vertical s) := by
  constructor
  · intro p x
    constructor
    · rintro ⟨y, ⟨e, a⟩, z, ⟨b, f⟩, h⟩
      exact ⟨(x.1, z.2), ⟨rfl, a.symm ▸ f⟩, z, ⟨b ▸ e, rfl⟩, h⟩
    · rintro ⟨y, ⟨a, e⟩, z, ⟨f, b⟩, h⟩
      exact ⟨(z.1, x.2), ⟨a.symm ▸ f, rfl⟩, z, ⟨rfl, b ▸ e⟩, h⟩
  · apply (church_rosser_iff _ _).mpr
    rintro x y z ⟨e, a⟩ ⟨b, f⟩
    exact ⟨(y.1, z.2), ⟨rfl, a ▸ f⟩, ⟨b ▸ e, rfl⟩⟩

/-- The second modality also allows a single wait. Either order takes
one or two steps along the first relation. -/
def stay (r : Frame W) : Frame W := fun x y => r x y ∨ x = y

theorem stay_commutes (r : Frame W) : Commute r (stay r) := by
  intro p x
  constructor
  · rintro ⟨y, e, z, f | rfl, h⟩
    · exact ⟨y, Or.inl e, z, f, h⟩
    · exact ⟨x, Or.inr rfl, y, e, h⟩
  · rintro ⟨y, e | rfl, z, f, h⟩
    · exact ⟨y, e, z, Or.inl f, h⟩
    · exact ⟨z, f, z, Or.inr rfl, h⟩

/-- Two exits from a hub lead to separate absorbing destinations. -/
def fork : Frame (Option Bool)
  | none, y => y ≠ none
  | some b, y => y = some b

theorem commute_without_convergence :
    Commute fork (stay fork) ∧ ¬ChurchRosser fork (stay fork) := by
  refine ⟨stay_commutes fork, fun h => ?_⟩
  obtain ⟨t, e, f⟩ := (church_rosser_iff _ _).mp h none (some false) (some true)
    (by simp [fork]) (Or.inl (by simp [fork]))
  simp [fork, stay] at e f
  grind

end Philosophy.Logic.Studies.Modal
