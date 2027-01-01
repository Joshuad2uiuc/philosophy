module

public import Philosophy.Arguments.ExternalWorld.Readings
public import Philosophy.Arguments.ExternalWorld.Comparison

/-!
# Moore — Proof of an external world

Track which methods actually support the comparison. A target can supply an indication without
underwriting its interpretation.
-/

@[expose] public section
namespace Philosophy.Arguments.ExternalWorld

namespace Revision
open Comparison

open Gate Stance
variable {I : Type}
structure Checks (I : Type) where
  status : I → Audience
  checkedBy : I → I → Prop

def usable (a : Audience) := a.warning = false ∧ a.stance ≠ believesDream

inductive Route (c : Checks I) : I → Prop where
  | prior (i : I) : (c.status i).prior = true → Route c i
  | compare (i j : I) : c.checkedBy i j → usable (c.status j) →
      (c.status j).assumes = true → Route c j → Route c i

def independent (c : Checks I) (i : I) :=
  (c.status i).prior = false ∧ usable (c.status i) ∧ Route c i

def gauge : Bool := false
def stick : Bool := true
def tools (j : Bool) : Checks Bool :=
  ⟨fun i => if i then settled calm else trust calm,
    fun t u => t = gauge ∧ u = j⟩

theorem flat (j : Bool) :
    first openGate ((tools j).status gauge) ∧
    ¬first assumed ((tools j).status gauge) :=
  ⟨(first_iff ..).mpr ⟨rfl,rfl,(by intro h; cases h),rfl⟩,fun k => by
    have z := ((first_iff ..).mp k).2.2.2
    cases z⟩

theorem foundation (c : Checks I) (group : I → Prop)
    (closed : ∀ i j, group i → c.checkedBy i j → group j)
    {i : I} (h : Route c i) (g : group i) :
    ∃ j, group j ∧ (c.status j).prior = true := by
  induction h with
  | prior j p => exact ⟨j,g,p⟩
  | compare i j t _ _ _ ih => exact ih (closed i j g t)

theorem split (j : Bool) : independent (tools j) gauge ↔ j = stick := by
  cases j
  · refine ⟨fun h => ?_,fun h => by contradiction⟩
    obtain ⟨i,rfl,p⟩ := foundation (tools false) (· = gauge)
      (fun _ _ _ t => t.2) h.2.2 rfl
    exact (Bool.false_ne_true p).elim
  exact ⟨fun _ => rfl,fun _ => ⟨rfl,⟨rfl,by decide⟩,
    .compare gauge stick ⟨rfl,rfl⟩ ⟨rfl,by decide⟩ rfl (.prior stick rfl)⟩⟩

theorem financed (a : Audience) :
    Argument assumed a false false ↔
    a.warning = false ∧ a.assumes = true ∧ a.prior = true := by
  simp [revision,supports,access]
  grind

theorem immediate (s : I → Audience) (e : I → I → Prop)
    (t j : I) (k : e t j) (h : Argument assumed (s j) false false)
    (u : (s j).stance ≠ believesDream) :
    Route ⟨s,e⟩ t := by
  obtain ⟨a,b,c⟩ := (financed _).mp h
  exact .compare _ _ k ⟨a,u⟩ b (.prior j c)

theorem closure_rule (c : Checks I) (i : I) :
    Route c i ↔ ∀ P : I → Prop,
      (∀ j, (c.status j).prior = true → P j) →
      (∀ t j, c.checkedBy t j → usable (c.status j) → (c.status j).assumes = true →
        P j → P t) → P i := by
  constructor
  · intro r P h s
    induction r with
    | prior j a => exact h j a
    | compare t j a b d _ ih => exact s t j a b d ih
  exact fun h => h _ Route.prior Route.compare
def single (a : Audience) : Checks Unit := ⟨fun _ => a,fun _ _ => True⟩
theorem recovered (a : Audience) : independent (single a) () ↔ first assumed a := by
  constructor
  · intro h
    obtain ⟨_,_,z⟩ := foundation _ (fun _ => True) (fun _ _ _ _ => trivial) h.2.2 trivial
    exact (Bool.false_ne_true (h.1.symm.trans z)).elim
  intro h
  have k := ((first_iff ..).mp h).2.2.2
  cases k

inductive Tool where | meter | second | standard
open Tool
def chain (third : Bool) : Checks Tool :=
  ⟨fun i => match i with
    | standard => settled calm
    | _ => trust calm,
   fun i j => (i = meter ∧ j = second) ∨ (i = second ∧ j = meter) ∨
     (i = second ∧ j = standard ∧ third = true)⟩
theorem cycle : ¬independent (chain false) meter ∧ independent (chain true) meter := by
  constructor
  · intro h
    have k := (closure_rule _ _).mp h.2.2 (· = standard)
    have f : meter = standard := by
      apply k
      · intro j
        cases j <;> simp [chain,settled,trust]
      intro t j e _ _ g
      subst j
      simp [chain] at e
    cases f
  exact ⟨rfl,⟨rfl,by decide⟩,.compare meter second (.inl ⟨rfl,rfl⟩)
    ⟨rfl,by decide⟩ rfl (.compare second standard (.inr (.inr ⟨rfl,rfl,rfl⟩))
      ⟨rfl,by decide⟩ rfl (.prior standard rfl))⟩

def inspect (c : Checks I) (i : I) (readable : I → Prop) :=
  (c.status i).prior = false ∧
  Route {c with checkedBy := fun x y => readable x ∧ c.checkedBy x y} i
theorem safe_return (c : Checks I) (i : I) :
    independent c i ↔ inspect c i (fun _ => True) ∧ usable (c.status i) := by
  simp [independent,inspect,and_left_comm,and_assoc,and_comm]

theorem probes (j : Bool) :
    inspect (tools j) gauge (fun _ => True) ↔ j = stick := by
  have t : usable ((tools j).status gauge) := ⟨rfl,by intro h; cases h⟩
  rw [←split, safe_return, and_iff_left t]

def warning : Checks Bool := {tools stick with
  status := fun j => if j then settled calm else {trust calm with warning := true}}

theorem pressure :
    inspect warning gauge (fun _ => True) ∧ ¬independent warning gauge ∧
    ¬inspect warning gauge (· = stick) ∧ ¬supports assumed (warning.status gauge) := by
  refine ⟨⟨rfl,.compare gauge stick ⟨trivial,rfl,rfl⟩ ⟨rfl,by decide⟩ rfl
     (.prior stick rfl)⟩,fun h => Bool.false_ne_true h.2.1.1.symm,?_,
     fun h => Bool.false_ne_true h.1.symm⟩
  intro h
  have k := h.2
  cases k with
  | prior _ p => exact Bool.false_ne_true p
  | compare _ _ e => exact Bool.false_ne_true e.1
theorem one_source (a : Audience) :
    inspect (single a) () (fun _ => True) ↔ first assumed a := by
  rw [←recovered]
  constructor
  · intro h
    simp [inspect] at h
    obtain ⟨_,_,z⟩ := foundation _ (fun _ => True) (fun _ _ _ _ => trivial) h.2 trivial
    exact (Bool.false_ne_true (h.1.symm.trans z)).elim
  exact fun h => ((safe_return ..).mp h).1

end Revision

end Philosophy.Arguments.ExternalWorld
end
