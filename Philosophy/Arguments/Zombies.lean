module

public import Philosophy.Arguments.Zombies.Readings
public import Philosophy.Arguments.Zombies.Comparison

/-!
# Chalmers — Philosophical zombies

The explanatory test must derive the specified attribution of experience. For this existential
claim both qualities must belong to one macroscopic subject in each alternative.
-/

@[expose] public section
namespace Philosophy.Arguments.Zombies

namespace Revision
open Reconstruction Comparison

inductive Subject where
  | small (i : Bool)
  | whole (i : Bool)
  deriving DecidableEq
open Subject

structure Scene where
  red : Subject → Prop
  warm : Subject → Prop
abbrev Case := Bool → Scene
abbrev Report := Scene → Prop

def list (s : Scene) := (∃ x, s.red x) ∧ (∃ x, s.warm x)
def one (s : Scene) := ∃ x, s.red x ∧ s.warm x
def joint (s : Scene) := ∃ i, s.red (whole i) ∧ s.warm (whole i)
def bothMacro (s : Scene) := (∃ i, s.red (whole i)) ∧ (∃ j, s.warm (whole j))

def parts (r w : Bool → Prop) : Scene where
  red | small i => i = false | whole i => r i
  warm | small i => i = true | whole i => w i

def sample (f : Bool → Prop) : Case :=
  fun b => parts (fun j => j = false ∧ f b) (fun j => j = false ∧ f b)

def together : Case := sample fun _ => True
def apart : Case := sample fun b => b = false

-- Only the inquiry changes. The modal space and the actual relation
-- of causal dependence remain fixed across the two probes.
def tell (s : Story) (q : Report) (c : Case) : Story :=
  {s with feels := fun b => q (c b)}
def source : Story := {production with basis := fun _ => True}
def passes (q : Report) (c : Case) := answer broad stable (tell source q c)

theorem test (q : Report) (c : Case) :
    passes q c ↔ ∀ i, q (c i) := by
  have m := (initial law).1.1
  constructor
  · intro h
    exact fun i => h.2.elim (fun p => False.elim p) (fun k => k.2.2.2 i trivial)
  intro h
  exact ⟨m,.inr ⟨trivial,trivial,⟨false,trivial⟩,fun i _ => h i⟩⟩

theorem inventories (r w : Bool → Prop) : list (parts r w) :=
  ⟨⟨small false,rfl⟩,small true,rfl⟩

theorem coarse : passes list together ∧ passes list apart :=
  ⟨(test _ _).mpr (fun _ => inventories _ _),(test _ _).mpr (fun _ => inventories _ _)⟩

theorem constitutive (q : Report) :
    ¬answer narrow stable (tell source q together) ∧
    ¬answer narrow stable (tell source q apart) := by
  constructor <;> exact And.right

theorem exact_test (f : Bool → Prop) : passes joint (sample f) ↔ ∀ b, f b := by
  rw [test]
  constructor
  · intro k b
    obtain ⟨j,h,_⟩ := k b
    exact h.2
  exact fun k b => ⟨false,⟨rfl,k b⟩,rfl,k b⟩

theorem refined : passes joint together ∧ ¬passes joint apart :=
  ⟨(exact_test _).mpr (fun _ => trivial),fun h => Bool.noConfusion ((exact_test _).mp h true)⟩

theorem obstruction :
    tell source list together = tell source list apart ∧
    ¬∃ evaluate : Story → Prop, ∀ c, evaluate (tell source list c) ↔ passes joint c := by
  have eq : tell source list together = tell source list apart := by
    have e : (fun b => list (together b)) = fun b => list (apart b) := by
      funext b
      exact propext (iff_of_true (inventories _ _) (inventories _ _))
    simp only [tell,e]
  refine ⟨eq,?_⟩
  rintro ⟨evaluate,k⟩
  have h := (k together).mpr refined.1
  rw [eq] at h
  exact refined.2 ((k apart).mp h)

def smallOnly : Case := fun _ =>
  ⟨fun x => x = small false,fun x => x = small false⟩
def divide : Case := fun _ => parts (fun j => j = false) (fun j => j = true)
def exchange : Case := fun b => parts (fun j => j = b) (fun j => j = b)

theorem controls :
    (passes one smallOnly ∧ ¬passes joint smallOnly) ∧
    (passes bothMacro divide ∧ ¬passes joint divide) ∧
    (passes joint exchange ∧
      ¬∃ i, ∀ b, (exchange b).red (whole i) ∧ (exchange b).warm (whole i)) := by
  simp only [test]
  refine ⟨⟨fun _ => ⟨small false,rfl,rfl⟩,?_⟩,⟨fun _ => ⟨⟨false,rfl⟩,true,rfl⟩,?_⟩,
    fun b => ⟨b,rfl,rfl⟩,?_⟩
  · intro k
    obtain ⟨_,e,_⟩ := k false
    contradiction
  · intro k
    obtain ⟨i,e,f⟩ := k true
    exact Bool.noConfusion ((show i = false from e).symm.trans (show i = true from f))
  rintro ⟨i,h⟩
  exact Bool.noConfusion ((show i = false from (h false).1).symm.trans
    (show i = true from (h true).1))

theorem embedding (s : Story) : tell s joint (sample s.feels) = s := by
  have e : (fun b => joint (sample s.feels b)) = s.feels := by
    funext b
    apply propext
    constructor
    · rintro ⟨_,h,_⟩
      exact h.2
    exact fun h => ⟨false,⟨rfl,h⟩,rfl,h⟩
  simp only [tell,e]

theorem original (s : Story) (m : M) (h : displays m) :
    (∀ r, answer r m (tell s joint (sample s.feels)) ↔ answer r m s) ∧
    ((answer broad m (tell s joint (sample s.feels)) ∧
      ¬answer narrow m (tell s joint (sample s.feels))) ↔
      m.Fixed m.q2 ∧ ¬s.constitutive ∧ s.causal ∧ s.jointFundamental ∧ entails s) ∧
    (m.filler W.shown = m.filler m.here → m.Two duplicate) ∧
    (m.filler W.shown ≠ m.filler m.here → ¬holds (m.row W.shown) duplicate) ∧
    (m.Fixed m.q2 → ¬m.Two duplicate) := by
  rw [embedding]
  have k := modal_rows h
  exact ⟨fun _ => Iff.rfl,(separation h s).1,k.1,k.2.1,k.2.2.1⟩

theorem still_modal :
    ¬stable.Two duplicate ∧
    ¬answer broad (worlds false true) (tell source joint together) ∧
    ¬answer broad (worlds false true) (tell source joint apart) ∧
    (∀ w, stable.diagonal w = (worlds false true).diagonal w) := by
  have h := hidden_duplicate broad (tell source joint together)
  exact ⟨h.2.2.2.2.1,h.2.2.2.1,(hidden_duplicate broad _).2.2.2.1,h.2.2.2.2.2⟩

def here (i : Bool) (s : Scene) := s.red (whole i) ∧ s.warm (whole i)
def fixedSubject (c : Case) := ∃ i, passes (here i) c

theorem centered :
    (∀ f, passes (here false) (sample f) ↔ passes joint (sample f)) ∧
    (∀ c, fixedSubject c → passes joint c) ∧
    (passes joint exchange ∧ ¬fixedSubject exchange ∧
      ∀ b, ∃ i, here i (exchange b) ∧ ∀ j, here j (exchange b) → j = i) := by
  refine ⟨?_,?_,controls.2.2.1,?_,?_⟩
  · intro f
    rw [test,exact_test]
    exact ⟨fun h b => (h b).1.2,fun h b => ⟨⟨rfl,h b⟩,rfl,h b⟩⟩
  · rintro c ⟨i,h⟩
    exact (test _ _).mpr (fun b => ⟨i,(test _ _).mp h b⟩)
  · rintro ⟨i,h⟩
    exact controls.2.2.2 ⟨i,(test _ _).mp h⟩
  exact fun b => ⟨b,⟨rfl,rfl⟩,fun _ h => h.1⟩

theorem marginal :
    (∀ c, passes joint c → passes list c) ∧
    (∀ c, passes joint c → passes bothMacro c) ∧
    ¬∃ evaluate : Story → Prop, ∀ c, evaluate (tell source bothMacro c) ↔ passes joint c := by
  constructor
  · intro c h
    apply (test _ _).mpr
    intro b
    obtain ⟨i,r,w⟩ := (test _ _).mp h b
    exact ⟨⟨whole i,r⟩,whole i,w⟩
  have k : ∀ c, passes joint c → passes bothMacro c := by
    intro c h
    apply (test _ _).mpr
    intro b
    obtain ⟨i,r,w⟩ := (test _ _).mp h b
    exact ⟨⟨i,r⟩,i,w⟩
  refine ⟨k,?_⟩
  rintro ⟨evaluate,d⟩
  have e : (fun b => bothMacro (together b)) = fun b => bothMacro (divide b) := by
    funext b
    exact propext (iff_of_true ((test _ _).mp (k _ refined.1) b)
      ((test _ _).mp controls.2.1.1 b))
  have eq : tell source bothMacro together = tell source bothMacro divide := by
    simp only [tell,e]
  have y := (d together).mpr refined.1
  rw [eq] at y
  exact controls.2.1.2 ((d divide).mp y)
end Revision

end Philosophy.Arguments.Zombies
end
