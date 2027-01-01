module

public import Philosophy.Arguments.Maximin.Readings
public import Philosophy.Arguments.Maximin.Comparison

/-!
# Rawls — Maximin in the original position

Hold basic liberties secure before trading material advantages across possible outcomes.
-/

@[expose] public section
namespace Philosophy.Arguments.Maximin

namespace Revision
open Comparison
open Comparison.View

-- Two turns, two speakers, two views.
abbrev Forum := Bool → Bool → Bool → Prop
def turns : Forum := fun person turn _ => person = turn
def ban : Forum := fun person turn view => person = turn ∧ view = false
def advocacy (f : Forum) (i v : Bool) := ∃ t, f i t v
def intact (f : Forum) := ∀ i v, advocacy f i v
def equalVoice (f : Forum) := ∀ i j v, advocacy f i v ↔ advocacy f j v
def ranks (v : View) (f : Forum) (x : Coin) (g : Forum) (y : Coin) :=
  intact f ∧ (¬intact g ∨ prefers v x y)

theorem inherited :
    ¬prefers bottom (swap 1 15) (fixed 6 6) ∧
    prefers prospects (swap 1 15) (fixed 6 6) := by
  simp [((Comparison.reversal _).1)]

theorem scope : intact turns ∧ equalVoice turns ∧ ¬intact ban ∧ equalVoice ban := by
  simp [intact,equalVoice,advocacy,turns,ban]

theorem probes :
    ranks prospects turns (swap 1 15) turns (fixed 6 6) ∧
    ¬ranks prospects ban (swap 1 15) turns (fixed 6 6) ∧
    ranks prospects turns (fixed 6 6) ban (swap 1 15) :=
  ⟨⟨scope.1,.inr inherited.2⟩,fun h => scope.2.2.1 h.1,scope.1,.inl scope.2.2.1⟩

theorem ordinary (v : View) (x y : Coin) (f g : Forum) (a : intact f) (b : intact g) :
    ranks v f x g y ↔ prefers v x y := by simp [ranks,a,b]

theorem dominance (v : View) (x y : Coin) :
    ranks v turns x ban y ∧ ¬ranks v ban y turns x :=
  ⟨⟨scope.1,.inl scope.2.2.1⟩,fun h => scope.2.2.1 h.1⟩

-- Any finite debit to the material score admits an offset.
theorem debit (k : Nat) :
    score prospects (fixed 6 6) + k < score prospects (fixed (k+7) (k+7)) ∧
    ¬ranks prospects ban (fixed (k+7) (k+7)) turns (fixed 6 6) := by
  refine ⟨?_, (dominance _ _ _).2⟩
  rw [(Comparison.benchmark ..).1,(Comparison.benchmark ..).1]
  omega

abbrev Draw := Bool → Forum
def branch : Draw := fun outcome i t v => i = t ∧ (v = false ∨ i = outcome)
def attainable (D : Draw) := ∀ i v, ∃ s, advocacy (D s) i v
def protectedDraw (D : Draw) := ∀ s, intact (D s)
def ranksDraw (D : Draw) (x : Coin) (E : Draw) (y : Coin) :=
  protectedDraw D ∧ (¬protectedDraw E ∨ prefers prospects x y)

theorem chance :
    attainable branch ∧ (∀ s, ¬intact (branch s)) ∧
    (∀ i s, advocacy (branch s) i true ↔ i = s) ∧
    ¬ranksDraw branch (swap 1 15) (fun _ => turns) (fixed 6 6) := by
  have no : ∀ s, ¬intact (branch s) := by
    intro s h
    have k := h (!s) true
    cases s <;> simp [advocacy,branch] at k
  exact ⟨fun i _ => ⟨i,i,rfl,.inr rfl⟩,no,by simp [advocacy,branch],
    fun h => no false (h.1 false)⟩

theorem certain_forum (f g : Forum) (x y : Coin) :
    ranksDraw (fun _ => f) x (fun _ => g) y ↔ ranks prospects f x g y := by
  simp [ranksDraw,protectedDraw,ranks]

theorem random_probes :
    ranksDraw (fun _ => turns) (swap 1 15) (fun _ => turns) (fixed 6 6) ∧
    ¬ranksDraw (fun _ => ban) (swap 1 15) (fun _ => turns) (fixed 6 6) := by
  rw [certain_forum,certain_forum]
  exact ⟨probes.1,probes.2.1⟩

end Revision

end Philosophy.Arguments.Maximin
end
