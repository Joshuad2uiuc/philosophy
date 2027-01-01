module

public import Std

/-!
# Singer — The shallow pond

If £5 from everyone would suffice, must I give a sixth pound when others fall short?
-/

@[expose] public section
namespace Philosophy.Arguments.ShallowPond

namespace Reconstruction

/-- Harm left after contributing n units, and a moral comparison of two outlays.
    A smaller residual denotes prevention of a bad, not merely technical efficiency. -/
structure Rescue where
  miles : Nat
  otherDonors : Nat
  capacity : Nat
  harm : Nat → Nat
  light : Nat → Nat → Prop

def Opportunity (c : Rescue) (n : Nat) : Prop :=
  ∃ m, n < m ∧ m ≤ c.capacity ∧ c.harm m < c.harm n ∧ c.light n m

/-- A possible further requirement may narrow this set. Singer supplies one exclusion. -/
def Respects (c : Rescue) (permit : Nat → Prop) : Prop :=
  (∃ n, permit n) ∧ ∀ n, permit n → n ≤ c.capacity ∧ ¬ Opportunity c n

def Requires (c : Rescue) (t : Nat) : Prop :=
  ∀ permit, Respects c permit → ∀ n, permit n → t ≤ n

def widest (c : Rescue) (n : Nat) : Prop := n ≤ c.capacity ∧ ¬ Opportunity c n

theorem feasible (c : Rescue) : Respects c (widest c) := by
  refine ⟨⟨c.capacity, Nat.le_refl _, ?_⟩, fun _ h => h⟩
  rintro ⟨m, hm, hcap, _⟩
  omega

/-- This characterization needs neither decreasing harm nor additive sacrifices. -/
theorem requires_iff (c : Rescue) (t : Nat) :
    Requires c t ↔ ∀ n, n < t → Opportunity c n := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := (feasible c).1
    have bound := h _ (feasible c) k hk
    have cap := hk.1
    apply Classical.byContradiction
    intro no
    have low := h _ (feasible c) n ⟨by omega, no⟩
    omega
  · intro h permit ok n admissible
    exact Nat.le_of_not_lt fun small => (ok.2 n admissible).2 (h n small)

theorem distance_and_numbers (c : Rescue) (d b t : Nat) :
    Requires {c with miles := d, otherDonors := b} t ↔ Requires c t := Iff.rfl

theorem transport {c d : Rescue}
    (translate : ∀ n, Opportunity c n → Opportunity d n) {t : Nat} (h : Requires c t) :
    Requires d t := by
  rw [requires_iff] at *
  exact fun n hn => translate n (h n hn)

/-- A change of units in recording harm need not disturb the inference.
    Sufficient reach and preserved judgments about sacrifice do matter. -/
theorem remote_aid (near far : Rescue) (scale : Nat → Nat)
    (preserves : ∀ x y, x < y → scale x < scale y)
    (effective : ∀ n, far.harm n = scale (near.harm n))
    (reach : near.capacity ≤ far.capacity)
    (cost : ∀ n m, near.light n m → far.light n m)
    (t : Nat) (duty : Requires near t) : Requires far t := by
  refine transport ?_ duty
  rintro n ⟨m, more, ok, saves, light⟩
  refine ⟨m, more, Nat.le_trans ok reach, ?_, cost _ _ light⟩
  rw [effective, effective]
  exact preserves _ _ saves

/-- Every extra unit covers one outstanding need. The moral cutoff is cumulative.
    Going past it is no longer certified as a light sacrifice. -/
def fund (miles others need pledged cap cutoff : Nat) : Rescue :=
  ⟨miles, others, cap, fun n => need - (pledged + n), fun _ m => m ≤ cutoff⟩

theorem fund_opportunity (d b need paid cap cutoff n : Nat) :
    Opportunity (fund d b need paid cap cutoff) n ↔
    n < cap ∧ n < cutoff ∧ paid+n < need := by
  simp only [Opportunity, fund]
  constructor
  · rintro ⟨m, _, _, _, _⟩
    omega
  · intro h
    exact ⟨n+1, by omega, by omega, by omega, by omega⟩

theorem fund_threshold (d b need paid cap cutoff t : Nat) :
    Requires (fund d b need paid cap cutoff) t ↔
    t ≤ min cap (min cutoff (need - paid)) := by
  simp only [requires_iff, fund_opportunity]
  constructor
  · intro h
    by_cases zero : t = 0
    · omega
    · have := h (t-1) (by omega)
      omega
  · intro h n hn
    omega

theorem earlier_gifts (d b need x y cap cutoff t : Nat) (h : x ≤ y)
    (later : Requires (fund d b need y cap cutoff) t) :
    Requires (fund d b need x cap cutoff) t := by
  rw [fund_threshold] at later ⊢
  omega

/-- The £5 argument. Everyone's equal contribution would suffice, but whether
    a sixth unit is required depends on the actual commitments of the others. -/
def appeal (b paid : Nat) : Rescue := fund 10000 b (5*b+5) paid 10 10

theorem sixth_unit (b paid : Nat) : Requires (appeal b paid) 6 ↔ paid < 5*b := by
  unfold appeal
  rw [fund_threshold]
  omega

theorem fair_share_under_compliance (b : Nat) :
    Requires (appeal b (5*b)) 5 ∧ ¬ Requires (appeal b (5*b)) 6 := by
  simp only [appeal, fund_threshold]
  omega

def capped (c : Rescue) (share n : Nat) : Prop := n ≤ share ∧ widest c n

/-- A fair-share exemption can be encoded either by reducing the sacrifice
    cutoff or by keeping the case fixed and rejecting Singer's exclusion. -/
theorem compliance_conflict (b paid : Nat) (missing : paid < 5*b) :
    (¬ ∃ n, capped (appeal b paid) 5 n) ∧
    widest (fund 10000 b (5*b+5) paid 10 5) 5 := by
  constructor
  · rintro ⟨n, within, admissible⟩
    have := (sixth_unit b paid).mpr missing _ (feasible _) n admissible
    omega
  · exact ⟨Nat.le.intro (k := 5) rfl, by rw [fund_opportunity]; omega⟩

def pond : Rescue := fund 0 0 1 0 1 1

theorem pond_and_relief (d b : Nat) :
    Requires pond 1 ∧ Requires (fund d b 1 0 1 1) 1 ∧
    ¬ Requires (fund d b 1 1 1 1) 1 ∧ ¬ Requires (fund d b 1 0 0 1) 1 := by
  simp [pond, fund_threshold]

/-- A toy comparison of the two wordings at a single rescue.
    'size' and 'cost' are ordered moral stakes, not amounts of money. -/
def single (size : Nat) (justified : Prop) : Rescue :=
  ⟨0,0,1,fun n => if n = 0 then size else 0,fun _ _ => justified⟩

theorem one_rescue (size : Nat) (ok : Prop) :
    Requires (single size ok) 1 ↔ 0 < size ∧ ok := by
  rw [requires_iff]
  constructor
  · intro h
    obtain ⟨m, more, _, saves, cheap⟩ := h 0 (by decide)
    simp [single, Nat.ne_of_gt more] at saves
    exact ⟨saves, cheap⟩
  · rintro ⟨bad, easy⟩ n small
    have : n = 0 := by omega
    subst n
    exact ⟨1, by decide, Nat.le_refl 1, bad, easy⟩

theorem moderate (size cost significant grave : Nat) (ordered : significant ≤ grave)
    (h : Requires (single size (grave ≤ size ∧ cost < significant)) 1) :
    Requires (single size (cost < size)) 1 := by
  rw [one_rescue] at h ⊢
  omega

theorem strict_separation :
    Requires (single 100 (7 < 100)) 1 ∧ ¬ Requires (single 100 (50 ≤ 100 ∧ 7 < 5)) 1 := by
  simp [one_rescue]

/-- A parcel is deliverable only as a whole. Marginal testing can miss a rescue. -/
def parcel : Rescue := ⟨10000, 0, 2, fun n => if n < 2 then 1 else 0, fun _ m => m ≤ 2⟩

theorem bundle_matters :
    Requires parcel 2 ∧ ¬ (parcel.harm 1 < parcel.harm 0) := by
  rw [requires_iff]
  refine ⟨?_, by decide⟩
  intro n small
  exact ⟨2, small, by decide, by simp [parcel, small], Nat.le_refl 2⟩

end Reconstruction

end Philosophy.Arguments.ShallowPond
end
