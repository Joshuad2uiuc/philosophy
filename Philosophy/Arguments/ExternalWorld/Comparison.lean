module

public import Philosophy.Arguments.ExternalWorld.Reconstruction

/-!
# Moore — Proof of an external world

When does the display give someone grounds for the hand premise, and what can that person use
it to establish?
-/

@[expose] public section
namespace Philosophy.Arguments.ExternalWorld

namespace Comparison
open Reconstruction

inductive Stance where | calm | considers | believesDream deriving DecidableEq
open Stance
structure Audience where
  assumes : Bool
  prior : Bool
  warning : Bool
  stance : Stance
inductive Gate where | openGate | entitled | assumed deriving DecidableEq
open Gate
def access (v : Gate) (a : Audience) (backing : Prop) : Prop :=
  match v with
  | openGate => True
  | entitled => backing
  | assumed => a.assumes = true
def supports (v : Gate) (a : Audience) :=
  a.warning = false ∧ access v a (a.prior = true)
def relies (v : Gate) (a : Audience) :=
  supports v a ∧ a.stance ≠ believesDream

-- For a first warrant, the support must survive withdrawal of the target assumption.
def first (v : Gate) (a : Audience) :=
  a.prior = false ∧ relies v a ∧ supports v {a with assumes := false}

def settled (s : Stance) : Audience := ⟨true,true,false,s⟩
def trust (s : Stance) : Audience := ⟨true,false,false,s⟩
def neutral : Audience := ⟨false,false,false,calm⟩

theorem results (v : Gate) :
    supports v (settled calm) ∧
    (supports v (trust calm) ↔ v ≠ entitled) ∧
    (supports v neutral ↔ v = openGate) ∧
    (∀ a, a.warning = true → ¬supports v a) ∧
    relies v (settled considers) ∧
    (∀ p, supports v ⟨true,p,false,believesDream⟩ ↔ p = true ∨ v ≠ entitled) ∧
    (∀ p, ¬relies v ⟨true,p,false,believesDream⟩) ∧
    (first v (trust calm) ↔ v = openGate) := by
  cases v <;> simp [supports,access,trust,neutral,relies,first,settled] <;> grind

theorem original :
    (∀ info, know Case.display info (gestures sample) →
      know Case.display info (external sample)) ∧
    know Case.display checked (gestures sample) ∧
    ¬know Case.display looks (gestures sample) := by
  refine ⟨fun _ h => closure h cross_check.2.2.2.1.2.2,
    cross_check.2.2.1.2.1,gap.2.2.1⟩

theorem first_iff (v : Gate) (a : Audience) :
    first v a ↔ a.prior = false ∧ a.warning = false ∧ a.stance ≠ believesDream ∧
      v = openGate := by
  cases v <;> simp [first,relies,supports,access] <;> grind

-- Claims: false for the hand, true for the background.
-- allow permits an unpaid assumption as a leaf.
inductive Argument (v : Gate) (a : Audience) (allow : Bool) : Bool → Prop
  | prior : a.prior = true → Argument v a allow true
  | visual : a.warning = false → v = openGate → Argument v a allow false
  | standing : a.warning = false → v = assumed → a.assumes = true → allow = true →
      Argument v a allow false
  | grounded : a.warning = false → v = assumed → a.assumes = true → a.prior = true →
      Argument v a allow false
  | backed : a.warning = false → v = entitled → Argument v a allow true →
      Argument v a allow false
  | infer : Argument v a allow false → Argument v a allow true

-- No self-financing proof by cycling between backing and inference.
theorem source {v : Gate} {a : Audience} {b q : Bool} (t : Argument v a b q) :
    (q = true ∧ a.prior = true) ∨ (supports v a ∧ (v = assumed → b = true ∨ a.prior = true)) := by
  induction t with
  | prior h => exact .inl ⟨rfl,h⟩
  | visual h v => subst v; exact .inr ⟨⟨h,trivial⟩,by simp⟩
  | standing h v k u => subst v; exact .inr ⟨⟨h,k⟩,fun _ => .inl u⟩
  | grounded h v k t => subst v; exact .inr ⟨⟨h,k⟩,fun _ => .inr t⟩
  | backed h v _ ih =>
    subst v
    exact ih.elim (fun a => .inr ⟨⟨h,a.2⟩,by simp⟩) Or.inr
  | infer _ ih => exact ih.elim (fun x => Bool.noConfusion x.1) Or.inr

theorem revision (v : Gate) (a : Audience) (b : Bool) :
    Argument v a b false ↔ supports v a ∧ (v = assumed → b = true ∨ a.prior = true) := by
  constructor
  · intro t
    exact (source t).resolve_left (fun h => Bool.noConfusion h.1)
  rintro ⟨⟨h,k⟩,u⟩
  cases v with
  | openGate => exact .visual h rfl
  | entitled => exact .backed h rfl (.prior k)
  | assumed => exact (u rfl).elim (.standing h rfl k) (.grounded h rfl k)

theorem fresh (v : Gate) (a : Audience) :
    first v a ↔ a.prior = false ∧ a.stance ≠ believesDream ∧
      Argument v a false false := by
  rw [revision,first_iff]
  cases v <;> simp [supports,access] <;> grind

theorem indebted :
    Argument assumed (trust calm) true true ∧
    ¬Argument assumed (trust calm) false true ∧
    ¬Argument entitled (trust calm) true true ∧
    Argument openGate (trust calm) false true := by
  refine ⟨.infer (.standing rfl rfl rfl rfl),?_,?_,.infer (.visual rfl rfl)⟩
  · intro h
    simpa [trust] using source h
  · intro h
    simpa [supports,access,trust] using source h

def idle : Audience := ⟨false,true,false,calm⟩
theorem discharge :
    Argument assumed (settled calm) false false ∧
    ¬ Argument assumed idle true false ∧
    Argument entitled idle false false ∧
    Argument assumed idle false true ∧
    ¬first assumed (settled calm) := by
  refine ⟨.grounded rfl rfl rfl rfl,?_,.backed rfl rfl (.prior rfl),.prior rfl,?_⟩
  · simp [revision,supports,access,idle]
  simp [first_iff]

theorem unspecified (v : Gate) :
    (∀ b, supports v ⟨true,b,false,believesDream⟩) ↔ v ≠ entitled := by
  cases v <;> simp [supports,access]
end Comparison

end Philosophy.Arguments.ExternalWorld
end
