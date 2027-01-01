module

public import Std

/-!
# Hobbes — Covenants and the sword

Must the person who delivers first be safe against every rational reply, or can sufficiently
favorable odds justify delivery?
-/

@[expose] public section
namespace Philosophy.Arguments.Covenants

namespace Reconstruction

/- A promise to exchange performances at different times. The second move
   is specified even if it is never reached. All scores are differences up
   to a common additive constant. -/
inductive First where
  | deliver
  | withhold

inductive Second where
  | honor
  | breakWord

open First Second

structure Stake where
  exposed : Nat
  surplus : Nat
  vulnerable : 0 < exposed
  beneficial : 0 < surplus

def firstScore (d : Stake) : First → Second → Nat
  | withhold, _ => d.exposed
  | deliver, honor => d.exposed + d.surplus
  | deliver, breakWord => 0

structure Motive where
  temptation : Nat
  penalty : Nat
  exclusion : Nat

-- Compare retaining one's security with taking the immediate prize.
def replyScore (m : Motive) : Second → Nat
  | honor => m.penalty + m.exclusion
  | breakWord => m.temptation

def Rational (m : Motive) (r : Second) : Prop := ∀ t, replyScore m t ≤ replyScore m r

def Sequential (d : Stake) (m : Motive) (f : First) (r : Second) : Prop :=
  Rational m r ∧ ∀ g, firstScore d g r ≤ firstScore d f r

theorem honor_iff (m : Motive) :
    Rational m honor ↔ m.temptation ≤ m.penalty + m.exclusion := by
  constructor
  · exact fun h => h breakWord
  intro h t
  cases t
  · exact Nat.le_refl _
  · exact h

theorem breach_iff (m : Motive) :
    Rational m breakWord ↔ m.penalty + m.exclusion ≤ m.temptation := by
  constructor
  · exact fun h => h honor
  intro h t
  cases t
  · exact h
  · exact Nat.le_refl _

theorem equilibrium_iff (d : Stake) (m : Motive) (f : First) (r : Second) :
    Sequential d m f r ↔
      (f = deliver ∧ r = honor ∧ m.temptation ≤ m.penalty + m.exclusion) ∨
      (f = withhold ∧ r = breakWord ∧ m.penalty + m.exclusion ≤ m.temptation) := by
  have a := d.vulnerable
  have b := d.beneficial
  have acts (p : First → Prop) : (∀ g, p g) ↔ p deliver ∧ p withhold :=
    ⟨fun h => ⟨h _, h _⟩, by rintro ⟨x,y⟩ g; cases g <;> assumption⟩
  cases f <;> cases r <;>
    simp [Sequential, acts, honor_iff, breach_iff, firstScore] <;> omega

theorem existence (d : Stake) (m : Motive) : ∃ f r, Sequential d m f r := by
  rcases Nat.le_total m.temptation (m.penalty + m.exclusion) with h | h
  · exact ⟨deliver, honor, (equilibrium_iff ..).mpr (.inl ⟨rfl, rfl, h⟩)⟩
  · exact ⟨withhold, breakWord, (equilibrium_iff ..).mpr (.inr ⟨rfl, rfl, h⟩)⟩

theorem indifference (d : Stake) (m : Motive) :
    Sequential d m deliver honor ∧ Sequential d m withhold breakWord ↔
    m.penalty + m.exclusion = m.temptation := by
  simp only [equilibrium_iff]
  simp
  omega

variable {S : Type}

-- A first mover does not know which motive is actual and cannot rely
-- on favorable tie breaking. The second mover knows their own motive.
def Assured (d : Stake) (live : S → Prop) (m : S → Motive) : Prop :=
  ∀ s, live s → ∀ r, Rational (m s) r →
    firstScore d withhold r ≤ firstScore d deliver r

theorem assurance_iff (d : Stake) (live : S → Prop) (m : S → Motive) :
    Assured d live m ↔ ∀ s, live s →
      (m s).temptation < (m s).penalty + (m s).exclusion := by
  constructor
  · intro a s hs
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_le_of_lt d.vulnerable (a s hs breakWord ((breach_iff _).mpr h))
  intro a s hs r hr
  cases r with
  | honor => exact Nat.le_add_right _ _
  | breakWord => exact (Nat.not_le_of_lt (a s hs) ((breach_iff _).mp hr)).elim

theorem assurance_in_play (d : Stake) (live : S → Prop) (m : S → Motive) :
    Assured d live m ↔
    ∀ s, live s → ∀ f r, Sequential d (m s) f r → f = deliver ∧ r = honor := by
  rw [assurance_iff]
  constructor
  · intro a s hs f r eq
    rcases (equilibrium_iff ..).mp eq with h | h
    · exact ⟨h.1,h.2.1⟩
    exact (Nat.not_le_of_lt (a s hs) h.2.2).elim
  intro h s hs
  apply Nat.lt_of_not_ge
  intro bad
  have e := (equilibrium_iff d (m s) withhold breakWord).mpr (.inr ⟨rfl,rfl,bad⟩)
  have impossible := (h s hs _ _ e).1
  cases impossible

-- A change in the credible scenarios. An objection based solely on a
-- danger already present at the time of promise does not pass this test.
def FreshGround (old now : S → Prop) (m : S → Motive) : Prop :=
  ∃ s, now s ∧ ¬ old s ∧ Rational (m s) breakWord

theorem new_ground_iff (d : Stake) (old now : S → Prop) (m : S → Motive)
    (original : Assured d old m) : FreshGround old now m ↔ ¬ Assured d now m := by
  rw [assurance_iff] at original ⊢
  constructor
  · rintro ⟨s,hs,_,r⟩ h
    exact Nat.not_le_of_lt (h s hs) ((breach_iff _).mp r)
  intro loss
  apply Classical.byContradiction
  intro blocked
  apply loss
  intro s hs
  apply Nat.lt_of_not_ge
  intro dang
  exact blocked ⟨s,hs,fun o => Nat.not_le_of_lt (original s o) dang,(breach_iff _).mpr dang⟩

theorem refinement (d : Stake) (old now : S → Prop) (m : S → Motive)
    (narrower : ∀ s, now s → old s) (original : Assured d old m) :
    Assured d now m := fun s hs => original s (narrower s hs)

def enforcement (tempt cost : S → Nat) (fine : Nat) (s : S) : Motive :=
  ⟨tempt s, fine, cost s⟩

theorem uniform_power (d : Stake) (live : S → Prop) (tempt cost : S → Nat) :
    (∃ fine, Assured d live (enforcement tempt cost fine)) ↔
    ∃ bound, ∀ s, live s → tempt s ≤ bound + cost s := by
  constructor
  · rintro ⟨fine,h⟩
    exact ⟨fine,fun s hs => Nat.le_of_lt ((assurance_iff ..).mp h s hs)⟩
  rintro ⟨k,h⟩
  refine ⟨k+1, (assurance_iff ..).mpr ?_⟩
  intro s hs
  have := h s hs
  simp only [enforcement]
  omega

theorem unbounded (d : Stake) :
    ¬ ∃ fine, Assured d (fun _ : Nat => True) (enforcement id (fun _ => 0) fine) := by
  rw [uniform_power]
  rintro ⟨k,h⟩
  have bad := h (k+1) True.intro
  simp at bad
  omega

-- With outside support at risk, abandonment can deter opportunism
-- without any public penalty. Immediate breach incentives still matter.
theorem no_sword_iff (d : Stake) (live : S → Prop) (tempt cost : S → Nat) :
    Assured d live (enforcement tempt cost 0) ↔ ∀ s, live s → tempt s < cost s := by
  simp [assurance_iff, enforcement]

-- Rival criterion. Weight two possible replies by their frequencies.
def weighted (d : Stake) (good bad : Nat) (f : First) :=
  good * firstScore d f honor + bad * firstScore d f breakWord

theorem risk_threshold (d : Stake) (good bad : Nat) :
    weighted d good bad withhold < weighted d good bad deliver ↔
    bad * d.exposed < good * d.surplus := by
  simp [weighted, firstScore, Nat.mul_add]

def grain : Stake := ⟨4, 2, by decide, by decide⟩
def prize (large : Bool) := if large then 4 else 2
def familiar (large : Bool) := large = false
def either (_ : Bool) := True
def stranger := enforcement prize (fun _ => 0) 3

theorem changed_stakes :
    Assured grain familiar stranger ∧ FreshGround familiar either stranger ∧
    ¬ Assured grain either stranger := by
  have a : Assured grain familiar stranger := by
    rw [assurance_iff]
    intro s hs
    change s = false at hs
    subst s
    decide
  have g : FreshGround familiar either stranger :=
    ⟨true, True.intro, by simp [familiar], (breach_iff _).mpr (by decide)⟩
  exact ⟨a,g,(new_ground_iff _ _ _ _ a).mp g⟩

theorem credible_power (fine : Nat) :
    Assured grain either (enforcement prize (fun _ => 0) fine) ↔ 5 ≤ fine := by
  rw [assurance_iff]
  constructor
  · intro h
    have g : 4 < fine := by simpa [enforcement, prize] using h true True.intro
    omega
  intro h s _
  cases s <;> simp [enforcement, prize] <;> omega

theorem associations :
    Assured grain either (enforcement prize (fun _ => 5) 0) := by
  rw [no_sword_iff]
  intro s _
  cases s <;> decide

theorem risk_rival :
    Rational (stranger false) honor ∧ Rational (stranger true) breakWord ∧
    weighted grain 3 1 withhold < weighted grain 3 1 deliver ∧
    ¬ Assured grain either stranger := by
  exact ⟨(honor_iff _).mpr (by decide), (breach_iff _).mpr (by decide),
    by decide, changed_stakes.2.2⟩

end Reconstruction

end Philosophy.Arguments.Covenants
end
