module

public import Std
import Philosophy.Logic.Paths

/-!
# Williamson — The argument against luminosity

Can you know you feel cold in the last cold moment if your confidence barely changes when the
feeling ends?
-/

@[expose] public section
namespace Philosophy.Arguments.Luminosity

namespace Reconstruction

-- Only the finitely many cases 0,...,n are at issue. C is the condition,
-- P being in a position to know, K actual knowledge, all of this same condition.
abbrev Profile := Nat → Prop
def luminous (n : Nat) (C P : Profile) : Prop := ∀ i, i ≤ n → C i → P i
def attends (n : Nat) (P K : Profile) : Prop := ∀ i, i < n → P i → K i
def margin (n : Nat) (C K : Profile) : Prop := ∀ i, i < n → K i → C (i+1)
def factive (n : Nat) (C P : Profile) : Prop := ∀ i, i ≤ n → P i → C i
def ends (n : Nat) (C : Profile) : Prop := C 0 ∧ ¬C n

variable {n : Nat} {C P K : Profile}

theorem propagate (lit : luminous n C P) (attention : attends n P K)
    (safe : margin n C K) (dawn : C 0) : ∀ i, i ≤ n → C i := by
  intro i
  induction i with
  | zero => exact fun _ => dawn
  | succ i ih =>
    intro le
    have here := Nat.le_of_succ_le le
    exact safe i le (attention i le (lit i here (ih here)))

theorem anti_luminosity (change : ends n C) (attention : attends n P K) (safe : margin n C K) :
    ¬luminous n C P :=
  fun lit => change.2 (propagate lit attention safe change.1 n (Nat.le_refl _))

-- Locate an actual failing case, even when C oscillates on the way.
theorem boundary (change : ends n C) : ∃ i, i < n ∧ C i ∧ ¬C (i+1) := by
  induction n with
  | zero => exact (change.2 change.1).elim
  | succ n ih =>
    by_cases last : C n
    · exact ⟨n,Nat.lt_succ_self _,last,change.2⟩
    · obtain ⟨i,h,c,e⟩ := ih ⟨change.1,last⟩
      exact ⟨i,Nat.lt_succ_of_lt h,c,e⟩

theorem countercase (change : ends n C) (attention : attends n P K) (safe : margin n C K) :
    ∃ i, i < n ∧ C i ∧ ¬C (i+1) ∧ ¬K i ∧ ¬P i := by
  obtain ⟨i,h,c,e⟩ := boundary change
  have unknown : ¬ K i := fun k => e (safe i h k)
  exact ⟨i,h,c,e,unknown,fun p => unknown (attention i h p)⟩

-- A and R say at which stages attention and the margin premise are required.
-- The two factivity inclusions are retained even in the countermodels.
def possible (n : Nat) (A R : Profile) : Prop :=
  ∃ c p k : Profile, ends n c ∧ luminous n c p ∧ factive n c p ∧ factive n p k ∧
    (∀ i, i < n → A i → p i → k i) ∧ (∀ i, i < n → R i → k i → c (i+1))

theorem exact_links (A R : Profile) :
    possible n A R ↔ ∃ i, i < n ∧ ¬(A i ∧ R i) := by
  constructor
  · rintro ⟨c,p,k,ch,lit,_,_,att,mar⟩
    obtain ⟨i,lt,h,e⟩ := boundary ch
    exact ⟨i,lt,fun both => e (mar i lt both.2 (att i lt both.1 (lit i (Nat.le_of_lt lt) h)))⟩
  · rintro ⟨j,lt,gap⟩
    let c : Profile := fun i => i ≤ j
    refine ⟨c,c,fun i => c i ∧ A i,⟨Nat.zero_le _,Nat.not_le_of_gt lt⟩,fun _ _ => id,
      fun _ _ => id,fun _ _ h => h.1,fun _ _ a h => ⟨h,a⟩,?_⟩
    rintro i _ r ⟨h,a⟩
    have diff : i ≠ j := fun eq => gap (eq ▸ And.intro a r)
    exact Nat.lt_of_le_of_ne h diff

-- Williamson, §4.5 p. 106. Case h is accessible when its distance from i
-- is at most r. Both cases are on the morning and the relation is reflexive there.
def near (n r i h : Nat) : Prop := i ≤ n ∧ h ≤ n ∧ i ≤ h+r ∧ h ≤ i+r
def knows (n r : Nat) (c : Profile) (i : Nat) : Prop := ∀ h, near n r i h → c h
def cold (k i : Nat) : Prop := i ≤ k

theorem band {k r i : Nat} (hot : k < n) (caseI : i ≤ n) :
    knows n r (cold k) i ↔ i+r ≤ k := by
  constructor
  · intro h
    by_cases c : i ≤ k
    · apply Nat.le_of_not_gt
      intro reaches
      have bad : k+1 ≤ k := h (k+1) ⟨caseI,hot,by omega,reaches⟩
      omega
    · exact (c (h i ⟨caseI,caseI,by omega,by omega⟩)).elim
  · intro h t close
    exact Nat.le_trans close.2.2.2 h

theorem williamson_model {j k : Nat} (g : j < k) (hot : k < n) :
    let c := cold k
    let know := knows n (k-j) c
    ends n c ∧ factive n c know ∧ attends n know know ∧ margin n c know ∧
      (∀ i, i ≤ n → (know i ↔ i ≤ j)) ∧ know 0 ∧ ¬luminous n c know := by
  have exactRange (i : Nat) (h : i ≤ n) : knows n (k-j) (cold k) i ↔ i ≤ j := by
    rw [band hot h]
    omega
  have ch : ends n (cold k) := ⟨Nat.zero_le _,Nat.not_le_of_gt hot⟩
  have att : attends n (knows n (k-j) (cold k)) (knows n (k-j) (cold k)) := fun _ _ => id
  have safe : margin n (cold k) (knows n (k-j) (cold k)) :=
    fun i hi h => Nat.lt_of_le_of_lt ((exactRange i (Nat.le_of_lt hi)).mp h) g
  exact ⟨ch,fun i hi h => Nat.le_trans ((exactRange i hi).mp h) (Nat.le_of_lt g),att,safe,
    exactRange,(exactRange 0 (Nat.zero_le _)).mpr (Nat.zero_le _),anti_luminosity ch att safe⟩

-- Two safety requirements on neighbouring cases. Scores here grade reliance,
-- not subjective probability. Similarity of basis is stipulated for neighbours.
def coarse (n : Nat) (c b k : Profile) : Prop :=
  ∀ i h, near n 1 i h → k i → b h → c h
def fine (n tolerance : Nat) (c k : Profile) (score : Nat → Nat) : Prop :=
  ∀ i h, near n 1 i h → k i → score i ≤ score h + tolerance → c h
def gradual (n tolerance : Nat) (score : Nat → Nat) : Prop :=
  ∀ i, i < n → score i ≤ score (i+1) + tolerance

theorem fine_margin {t : Nat} {score : Nat → Nat}
    (safety : fine n t C K score) (small : gradual n t score) : margin n C K :=
  fun i hi k => safety i (i+1) ⟨Nat.le_of_lt hi,hi,by omega,Nat.le_refl _⟩ k (small i hi)

-- The rival subject's confidence and feeling decline together. The threshold
-- for belief crosses exactly when cold ceases. Derive rather than stipulate
-- which beliefs satisfy the two safety tests.
def degree (n i : Nat) := n-i
def believes (n k i : Nat) : Prop := n-k ≤ degree n i
def safeBelief (n k i : Nat) : Prop :=
  believes n k i ∧ ∀ h, near n 1 i h → believes n k h → cold k h
def reliable (n k t i : Nat) : Prop :=
  believes n k i ∧ ∀ h, near n 1 i h → degree n i ≤ degree n h+t → cold k h

theorem accurate {k : Nat} (hot : k < n) (i : Nat) : believes n k i ↔ cold k i := by
  unfold believes degree cold
  omega

theorem safe_range {k : Nat} (hot : k < n) (i : Nat) : safeBelief n k i ↔ cold k i :=
  ⟨fun h => (accurate hot i).mp h.1,
    fun h => ⟨(accurate hot i).mpr h,fun j _ => (accurate hot j).mp⟩⟩

theorem reliable_range {k : Nat} (hot : k < n) (t i : Nat) :
    reliable n k t i ↔ i ≤ k ∧ (i < k ∨ t = 0) := by
  constructor
  · rintro ⟨belief,test⟩
    have coldNow : i ≤ k := (accurate hot i).mp belief
    refine ⟨coldNow,?_⟩
    by_cases z : t = 0
    · exact Or.inr z
    left
    have h : i+1 ≤ k := test (i+1) ⟨by omega,by omega,by omega,Nat.le_refl _⟩
      (by unfold degree; omega)
    exact h
  · rintro ⟨coldNow,drop⟩
    refine ⟨(accurate hot i).mpr coldNow,?_⟩
    intro h nearH close
    unfold near at nearH
    unfold degree at close
    unfold cold
    omega

theorem berker_model {k : Nat} (hot : k < n) :
    let c := cold k
    let b := believes n k
    let know := safeBelief n k
    ends n c ∧ gradual n 1 (degree n) ∧ factive n c know ∧ attends n know know ∧
      luminous n c know ∧ coarse n c b know ∧ ¬margin n c know ∧ ¬fine n 1 c know (degree n) := by
  have ch : ends n (cold k) := ⟨Nat.zero_le _,Nat.not_le_of_gt hot⟩
  have small : gradual n 1 (degree n) := by intro i hi; unfold degree; omega
  have att : attends n (safeBelief n k) (safeBelief n k) := fun _ _ => id
  have lit : luminous n (cold k) (safeBelief n k) := fun i _ => (safe_range hot i).mpr
  have failure : ¬margin n (cold k) (safeBelief n k) :=
    fun mar => anti_luminosity ch att mar lit
  exact ⟨ch,small,fun i _ => (safe_range hot i).mp,att,lit,fun _ h nearH p => p.2 h nearH,
    failure,fun safety => failure (fine_margin safety small)⟩

theorem tolerance_cutoff {k : Nat} (hot : k < n) (t : Nat) :
    luminous n (cold k) (reliable n k t) ↔ t = 0 := by
  constructor
  · intro h
    have edge := (reliable_range hot t k).mp (h k (Nat.le_of_lt hot) (Nat.le_refl _))
    exact edge.2.resolve_left (Nat.lt_irrefl _)
  · exact fun zero i _ hi => (reliable_range hot t i).mpr ⟨hi,Or.inr zero⟩

-- Across an arbitrary space of cases, propagation reaches exactly those cases
-- linked by a finite chain of admissible margins. No global continuity follows.
variable {W : Type}
inductive Path (R : W → W → Prop) (u : W) : W → Prop where
  | here : Path R u u
  | next {x y : W} : Path R u x → R x y → Path R u y

def transmits (R : W → W → Prop) (u v : W) : Prop :=
  ∀ c p k : W → Prop, (∀ x, c x → p x) → (∀ x, p x → k x) →
    (∀ x y, R x y → k x → c y) → c u → c v

theorem exact_scope (R : W → W → Prop) (u v : W) : transmits R u v ↔ Path R u v := by
  constructor
  · intro valid
    exact valid (Path R u) (Path R u) (Path R u) (fun _ => id) (fun _ => id)
      (fun _ _ edge path => .next path edge) .here
  · intro path c p k lit att mar start
    exact Logic.Paths.forward (p := c) ((Logic.Paths.directed Path.rec).mp path)
      (fun x y e h => mar x y e (att x (lit x h))) start

end Reconstruction

end Philosophy.Arguments.Luminosity
end
