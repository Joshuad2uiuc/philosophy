module

public import Philosophy.Arguments.Lottery.Readings
public import Philosophy.Arguments.Lottery.Comparison

/-!
# Kyburg — The lottery paradox

Test minimal conflicts against a claim using only opponents with a route independent of that
claim.
-/

@[expose] public section
namespace Philosophy.Arguments.Lottery

namespace Revision

open Comparison PolicyKind

inductive Claim (T : Type) where
  | draw | cancel | loss (i : T)
open Claim
variable {T W : Type}

def holds : Claim T → Option T → Prop
  | draw, w => w ≠ none
  | cancel, w => w = none
  | loss i, w => w ≠ some i

def stock (notice : Bool) (j : Claim T) := j ≠ cancel ∨ notice = true
def early (r : PolicyKind) (notice : Bool) :=
  warrant r (@holds T) (fun j => ¬stock notice j) (one draw)

theorem conflict_draw :
    minimal (@holds T) (fun j => j ≠ cancel) := by
  constructor
  · rintro ⟨w,e⟩
    cases w with
    | none => exact e draw (by simp) rfl
    | some i => exact e (loss i) (by simp) rfl
  · rintro (_|_|i) h
    · refine ⟨none,?_⟩
      rintro (_|_|i) v
      · exact False.elim (v.2 rfl)
      · exact False.elim (v.1 rfl)
      · simp [holds]
    · contradiction
    · refine ⟨some i,?_⟩
      rintro (_|_|j) v
      · simp [holds]
      · exact False.elim (v.1 rfl)
      · simp [holds]
        intro t
        exact v.2 (congrArg loss t.symm)

theorem flat (i : T) (n : Bool) :
    early (T := T) separate n ∧ ¬early (T := T) prior n := by
  refine ⟨⟨⟨some i,?_⟩,fun _ _ => trivial⟩,?_⟩
  · intro j h
    unfold one at h
    rw [h]
    simp [holds]
  · intro h
    exact (h.2 draw rfl).2 ⟨_,by simp,fun _ a b => b (Or.inl a),conflict_draw⟩

def permitted (means : T → W → Prop) (pool : T → Prop) (depends : T → T → Prop)
    (i : T) := survives means (fun j => pool j ∧ ¬ depends j i) i

def roots (backup : T → Prop) : Claim T → Claim T → Prop
  | loss i, draw => ¬backup i
  | _, _ => False

def retained (notice : Bool) (backup : T → Prop) (i : Claim T) :=
  permitted holds (stock notice) (roots backup) i

theorem direct_conflict (i : T) :
    minimal (@holds T) (fun j => j = draw ∨ j = cancel) := by
  constructor
  · rintro ⟨w,h⟩
    exact h draw (Or.inl rfl) (h cancel (Or.inr rfl))
  · rintro _ (rfl|rfl)
    · refine ⟨none,?_⟩
      rintro _ ⟨rfl|rfl,h⟩
      · contradiction
      · rfl
    · refine ⟨some i,?_⟩
      rintro _ ⟨rfl|rfl,h⟩
      · simp [holds]
      · contradiction

theorem boundary (i : T) (b : T → Prop) (n : Bool) :
    retained n b draw ↔ n = false ∧ ∃ j, ¬b j := by
  constructor
  · intro h
    constructor
    · cases n
      · rfl
      · exfalso
        apply h.2
        refine ⟨_,Or.inl rfl,?_,direct_conflict i⟩
        rintro _ (rfl|rfl) <;> simp [stock,roots]
    · apply Classical.byContradiction
      intro miss
      apply h.2
      refine ⟨_,by simp,?_,conflict_draw⟩
      rintro (_|_|j) a
      · simp [stock,roots]
      · contradiction
      · exact ⟨Or.inl a,fun bad => miss ⟨j,bad⟩⟩
  · rintro ⟨rfl,j,m⟩
    unfold retained permitted
    apply Comparison.unchanged
    · refine ⟨some j,?_⟩
      rintro (_|_|k) v
      · simp [holds]
      · simp [stock] at v
      · intro eq
        cases eq
        exact v.2 m
    · simp [stock,roots]

theorem tested (i : T) :
    retained false (@uncut T) draw ∧ ¬retained true (@uncut T) draw :=
  ⟨(boundary i _ _).mpr ⟨rfl,i,id⟩,fun h => Bool.noConfusion ((boundary i _ _).mp h).1⟩

theorem tickets (i : T) (n : Bool) (b : T → Prop) :
    ¬ retained n b (loss i) := by
  intro h
  apply h.2
  refine ⟨_,by simp,?_,conflict_draw⟩
  intro j k
  refine ⟨Or.inl k,?_⟩
  cases j <;> simp [roots]

def reconsider (means : T → W → Prop) (cut : T → Prop) (d : T → T → Prop)
    (q : T → Prop) := satisfies means q ∧ ∀ i, q i → permitted means (fun t => ¬cut t) d i

theorem earlier (means : T → W → Prop) (cut query : T → Prop) :
    reconsider means cut (fun _ _ => False) query ↔ warrant prior means cut query := by
  simp [reconsider,permitted,warrant,ready]

theorem lottery :
    ¬reconsider (@Reconstruction.lose (Fin 1000000)) uncut (fun _ _ => False) (one 7) ∧
    ¬reconsider (@Reconstruction.lose (Fin 1000000)) uncut (fun _ _ => False) (fun _ => True) := by
  rw [earlier,earlier]
  exact ⟨fun h => PolicyKind.noConfusion ((Comparison.lot prior).1.mp h),
    (Comparison.lot prior).2⟩

inductive Source where
  | paper
  | outside
  | copy (fromSource : Source)
open Source

def independentOrigin : Source → Prop
  | paper => False
  | outside => True
  | copy prev => independentOrigin prev

def copied : Nat → Source → Source
  | 0, p => p
  | n+1, p => copy (copied n p)

theorem ancestry (n : Nat) (p : Source) :
    independentOrigin (copied n p) ↔ independentOrigin p := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact ih

def backed (e : Source → Prop) (available : T → Source → Prop) (i : T) :=
  ∃ p, available i p ∧ e p

def editions (n : Nat) (extra : T → Prop) (i : T) (p : Source) :=
  p = copied (n+1) paper ∨ (extra i ∧ p = copied n outside)

theorem rebound (i : T) (n : Nat) (extra : T → Prop) :
    ¬retained false (backed (fun p => p ≠ paper) (editions n extra)) draw ∧
    (retained false (backed independentOrigin (editions n extra)) draw ↔ ∃ j, ¬extra j) := by
  rw [boundary i,boundary i]
  constructor
  · rintro ⟨_,j,h⟩
    exact h ⟨_,Or.inl rfl,by simp [copied]⟩
  · have h (j : T) : backed independentOrigin (editions n extra) j ↔ extra j := by
      constructor
      · rintro ⟨_,rfl|⟨a,rfl⟩,b⟩
        · exact False.elim ((ancestry _ _).mp b)
        · exact a
      · intro u
        exact ⟨_,Or.inr ⟨u,rfl⟩,(ancestry _ _).mpr trivial⟩
    simp only [h,true_and]

theorem partial_backup (n : Nat) :
    retained false (backed independentOrigin (editions n (fun i => i = true))) draw ∧
    ¬retained false (backed independentOrigin (editions n (fun _ : Bool => True))) draw := by
  rw [(rebound true _ _).2,(rebound true _ _).2]
  simp

theorem bulletin (i : T) (b : T → Prop) :
    ¬retained true b cancel ∧ ¬satisfies (@holds T) (fun _ => True) ∧
    satisfies (@holds T) (fun t => t ≠ draw) := by
  refine ⟨?_,fun ⟨w,h⟩ => h draw trivial (h cancel trivial),none,?_⟩
  · intro h
    apply h.2
    refine ⟨_,Or.inr rfl,?_,direct_conflict i⟩
    rintro _ (rfl|rfl) <;> simp [stock,roots]
  · rintro (_|_|j) v
    · contradiction
    · rfl
    · simp [holds]

end Revision

end Philosophy.Arguments.Lottery
end
