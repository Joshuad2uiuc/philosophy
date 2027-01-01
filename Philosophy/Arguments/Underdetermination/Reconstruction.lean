module

public import Std

/-!
# Duhem and Quine — Underdetermination

When does a failed prediction rule out a theory if its supporting assumptions can change?
-/

@[expose] public section
namespace Philosophy.Arguments.Underdetermination

namespace Reconstruction

universe u v w z
variable {T : Type u} {A : Type v} {X : Type w} {Y : Type z}

-- A package is a theory together with a permitted auxiliary setting.
structure Model (T : Type u) (A : Type v) (X : Type w) (Y : Type z) where
  allowed : T → A → Prop
  predict : T → A → X → Y

def Agrees (tested : X → Prop) (f g : X → Y) : Prop :=
  ∀ x, tested x → f x = g x

def Fits (m : Model T A X Y) (t : T) (tested : X → Prop) (data : X → Y) : Prop :=
  ∃ a, m.allowed t a ∧ Agrees tested (m.predict t a) data

def Identifies (m : Model T A X Y) (tested : X → Prop) : Prop :=
  ∀ t u d, Fits m t tested d → Fits m u tested d → t = u

def Mimics (m : Model T A X Y) (t u : T) (tested : X → Prop) : Prop :=
  ∀ a, m.allowed t a → ∃ b, m.allowed u b ∧ Agrees tested (m.predict u b) (m.predict t a)

variable (m : Model T A X Y) (S : X → Prop)

theorem disagreement (t : T) (a : A) (x : X) (d : X → Y)
    (hx : S x) (miss : m.predict t a x ≠ d x)
    {u : T} {b : A} (fit : Agrees S (m.predict u b) d) :
    u ≠ t ∨ b ≠ a := by
  by_cases hu : u = t
  · right
    intro hb
    subst u
    subst b
    exact miss (fit x hx)
  · exact Or.inl hu

-- The same setting must fit every observation in the record.
theorem refutation_iff (t : T) (d : X → Y) :
    ¬ Fits m t S d ↔ ∀ a, m.allowed t a → ∃ x, S x ∧ m.predict t a x ≠ d x := by
  constructor
  · intro h a allowed
    apply Classical.byContradiction
    intro none
    exact h ⟨a, allowed, fun x hx => Classical.byContradiction (fun bad => none ⟨x,hx,bad⟩)⟩
  · rintro witnesses ⟨a,allowed,agrees⟩
    obtain ⟨x,hx,bad⟩ := witnesses a allowed
    exact bad (agrees x hx)

theorem testing_more (S' : X → Prop) (more : ∀ x, S x → S' x)
    (t : T) (d : X → Y) (fit : Fits m t S' d) : Fits m t S d := by
  obtain ⟨a,allowed,agrees⟩ := fit
  exact ⟨a,allowed, fun x hx => agrees x (more x hx)⟩

theorem mimic_iff (t u : T) :
    Mimics m t u S ↔ ∀ d, Fits m t S d → Fits m u S d := by
  constructor
  · rintro repair d ⟨a,ha,f⟩
    obtain ⟨b,hb,g⟩ := repair a ha
    exact ⟨b,hb,fun x hx => (g x hx).trans (f x hx)⟩
  · intro matchData a ha
    exact matchData (m.predict t a) ⟨a,ha,fun _ _ => rfl⟩

theorem equivalence_iff (t u : T) :
    (∀ d, Fits m t S d ↔ Fits m u S d) ↔ (Mimics m t u S ∧ Mimics m u t S) := by
  rw [mimic_iff,mimic_iff]
  exact ⟨fun h => ⟨fun d => (h d).mp, fun d => (h d).mpr⟩,
    fun ⟨f,g⟩ d => ⟨f d, g d⟩⟩

theorem identification_iff :
    Identifies m S ↔
    ∀ t u, t ≠ u → ∀ a b, m.allowed t a → m.allowed u b →
      ∃ x, S x ∧ m.predict t a x ≠ m.predict u b x := by
  constructor
  · intro identifies t u different a b ha hb
    apply Classical.byContradiction
    intro none
    have fit : Fits m t S (m.predict u b) :=
      ⟨a,ha, fun x hx => Classical.byContradiction (fun h => none ⟨x,hx,h⟩)⟩
    exact different (identifies t u _ fit ⟨b,hb,fun _ _ => rfl⟩)
  · rintro sep t u data ⟨a,ha,f⟩ ⟨b,hb,g⟩
    apply Classical.byContradiction
    intro different
    obtain ⟨x,hx,neq⟩ := sep t u different a b ha hb
    exact neq ((f x hx).trans (g x hx).symm)

-- A control can identify the shared auxiliary. A measurement conditional
-- on that auxiliary can then identify the theory.
theorem control_and_test (control : X → Prop)
    (calibrate : ∀ t u a b, m.allowed t a → m.allowed u b →
      Agrees control (m.predict t a) (m.predict u b) → a = b)
    (conditional : ∀ t u a, m.allowed t a → m.allowed u a →
      Agrees S (m.predict t a) (m.predict u a) → t = u) :
    Identifies m (fun x => S x ∨ control x) := by
  rintro t u d ⟨a,ha,f⟩ ⟨b,hb,g⟩
  have agree : ∀ x, S x ∨ control x → m.predict t a x = m.predict u b x :=
    fun x h => (f x h).trans (g x h).symm
  have eq := calibrate t u a b ha hb (fun x h => agree x (Or.inr h))
  subst b
  exact conditional t u a ha hb (fun x h => agree x (Or.inl h))

-- If the contrast class of packages is finite, global separation has
-- a finite witness even over an infinite space of possible tests.
theorem finite_refutation (t : T) (d : X → Y) (options : List A)
    (covers : ∀ a, m.allowed t a → a ∈ options)
    (bad : ¬ Fits m t S d) :
    ∃ tests : List X, (∀ x ∈ tests, S x) ∧ tests.length ≤ options.length ∧
      ¬ Fits m t (fun x => x ∈ tests) d := by
  have witness := (refutation_iff m S t d).mp bad
  have pack : ∀ as : List A, ∃ xs : List X, (∀ x ∈ xs, S x) ∧ xs.length ≤ as.length ∧
      ∀ a ∈ as, m.allowed t a → ∃ x ∈ xs, m.predict t a x ≠ d x := by
    intro as
    induction as with
    | nil => exact ⟨[], by simp⟩
    | cons a rest ih =>
      obtain ⟨xs,hx,len,refute⟩ := ih
      by_cases ha : m.allowed t a
      · obtain ⟨x,tx,miss⟩ := witness a ha
        refine ⟨x::xs, ?_, by simpa using len, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | mem
          · exact tx
          · exact hx _ mem
        · intro b hb ok
          rcases List.mem_cons.mp hb with rfl | mem
          · exact ⟨x,List.mem_cons_self,miss⟩
          · obtain ⟨y,hy,ne⟩ := refute b mem ok
            exact ⟨y,List.mem_cons_of_mem _ hy,ne⟩
      · refine ⟨xs,hx,by simp; omega,?_⟩
        intro b hb ok
        rcases List.mem_cons.mp hb with rfl | mem
        · exact (ha ok).elim
        · exact refute b mem ok
  obtain ⟨xs,hx,len,refute⟩ := pack options
  exact ⟨xs,hx,len,(refutation_iff m _ t d).mpr (fun a ha => refute a (covers a ha) ha)⟩

-- A probe reads a signal through possibly reversed leads. The control
-- uses the same leads with a known zero signal.
inductive Probe where
  | signal | zero

def meter : Model Bool Bool Probe Bool where
  allowed := fun _ _ => True
  predict := fun t reversed q =>
    match q with
    | .signal => t ^^ reversed
    | .zero => reversed

def onlyProbe (p : Probe) := fun q => q = p

theorem each_test_repairable (t : Bool) (d : Probe → Bool) (q : Probe) :
    Fits meter t (onlyProbe q) d := by
  cases q with
  | signal =>
    refine ⟨t ^^ d .signal, trivial, ?_⟩
    rintro _ rfl
    simp [meter]
  | zero =>
    refine ⟨d .zero, trivial, ?_⟩
    rintro _ rfl
    rfl

theorem both_readings (t : Bool) (d : Probe → Bool) :
    Fits meter t (fun _ => True) d ↔ t = (d .signal ^^ d .zero) := by
  constructor
  · rintro ⟨a,_,agree⟩
    rw [← agree .signal trivial, ← agree .zero trivial]
    simp [meter]
  · intro eq
    refine ⟨d .zero,trivial,?_⟩
    intro q _
    cases q
    · simp [meter,eq]
    · rfl

theorem two_repairs :
    let d := fun _ : Probe => false
    meter.predict true false .signal ≠ d .signal ∧
    Agrees (onlyProbe .signal) (meter.predict true true) d ∧
    Agrees (onlyProbe .signal) (meter.predict false false) d ∧
    ¬ Fits meter true (fun _ => True) d ∧ Fits meter false (fun _ => True) d := by
  dsimp
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl
    rfl
  · rintro _ rfl
    rfl
  · rw [both_readings]
    decide
  · rw [both_readings]
    rfl

-- In a rival model each test has a separately adjustable error.
def freeMask (X : Type w) : Model Bool (X → Bool) X Bool where
  allowed := fun _ _ => True
  predict := fun t a x => t ^^ a x

theorem unlimited_repairs (t : Bool) (d : X → Bool) :
    Fits (freeMask X) t S d := by
  refine ⟨fun x => t ^^ d x, trivial, ?_⟩
  intro x _
  simp [freeMask]

-- Even infinitely many possible tests may be needed if restrictions
-- on the auxiliaries are dropped. Each setting hides a single error.
def oneError : Model Unit Nat Nat Bool where
  allowed := fun _ _ => True
  predict := fun _ a x => decide (x = a)

theorem unbounded_repairs :
    (∀ n : Nat, Fits oneError () (fun x => x < n) (fun _ => false)) ∧
    ¬ Fits oneError () (fun _ => True) (fun _ => false) := by
  constructor
  · intro n
    refine ⟨n,trivial,fun x hx => ?_⟩
    simp [oneError, Nat.ne_of_lt hx]
  · rintro ⟨a,_,h⟩
    have h' := h a trivial
    simp [oneError] at h'

theorem no_finite_refutation (tests : List Nat) :
    Fits oneError () (fun x => x ∈ tests) (fun _ => false) := by
  have bounded : ∀ x ∈ tests, x < tests.sum + 1 := by
    induction tests with
    | nil => simp
    | cons head tail ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · have bound := ih x h
        omega
  exact testing_more oneError (fun x => x ∈ tests) (fun x => x < tests.sum+1) bounded
    () _ (unbounded_repairs.1 _)

-- A missed alternative prevents identification even after two named
-- rivals have been separated by a decisive test.
inductive Account where
  | emission | wave | other
deriving DecidableEq

def alternatives : Model Account Unit Unit Bool where
  allowed := fun _ _ => True
  predict := fun t _ _ => decide (t = .emission)

theorem open_alternatives :
    let d := fun _ : Unit => false
    let tested := fun _ : Unit => True
    ¬ Fits alternatives .emission tested d ∧
    Fits alternatives .wave tested d ∧ Fits alternatives .other tested d ∧
    ¬ Identifies alternatives tested := by
  dsimp
  have hw : Fits alternatives .wave (fun _ => True) (fun _ => false) :=
    ⟨(),trivial,fun _ _ => rfl⟩
  have ho : Fits alternatives .other (fun _ => True) (fun _ => false) :=
    ⟨(),trivial,fun _ _ => rfl⟩
  refine ⟨?_,hw,ho,fun h => (show Account.wave ≠ .other by decide) (h _ _ _ hw ho)⟩
  rintro ⟨a,_,agree⟩
  have bad := agree () trivial
  simp [alternatives] at bad

end Reconstruction

end Philosophy.Arguments.Underdetermination
end
