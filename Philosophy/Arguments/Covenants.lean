module

public import Philosophy.Arguments.Covenants.Readings
public import Philosophy.Arguments.Covenants.Comparison

/-!
# Hobbes — Covenants and the sword

Distinguish exposure to default, receipt of the promised benefit and the right to transfer the
particular thing promised.
-/

@[expose] public section
namespace Philosophy.Arguments.Covenants

namespace Revision
open Comparison
open Comparison.Reading
-- A term restricts the use of particular means of survival.
inductive Means | funds | resistance | shelter deriving DecidableEq
open Means
abbrev Term := Means → Prop
def excludes (m : Means) : Term := fun k => k = m
def ransom := excludes funds
def submit := excludes resistance
-- A protection is an actually indispensable means under the stated conditions.
def compatible (protectedMeans : Term) (t : Term) := ∀ m, protectedMeans m → ¬ t m
def owed (h : History) (a : Bool) (p t : Term) :=
  due received h a ∧ compatible p t
def danger := excludes resistance

theorem inherited : ¬due trust original true ∧ due received original true ∧
    ¬due received original false :=
  ⟨fun k => (Comparison.return_debt _).mp k rfl,
    (Comparison.return_debt _).mpr (by intro h; cases h),
    fun k => by cases (Comparison.known _).mp k⟩

theorem test : owed original true danger ransom ∧ ¬owed original true danger submit ∧
    ¬owed original false danger ransom := by
  refine ⟨⟨inherited.2.1,?_⟩,fun k => k.2 resistance rfl rfl,
    fun k => inherited.2.2 k.1⟩
  simp [compatible,danger,ransom,excludes]

theorem safe_terms (h : History) (a : Bool) (p t : Term) (ok : compatible p t) :
    owed h a p t ↔ due received h a := ⟨And.left,fun d => ⟨d,ok⟩⟩

theorem extra (h : History) (a : Bool) (p t : Term) :
    owed h a p t ∧ ¬due trust h a ↔
      compatible p t ∧ a = true ∧ (fear h.start ∨ ∃ s ∈ h.later, fear s) := by
  rw [← Comparison.extra]
  exact ⟨fun k => ⟨k.1.2,k.1.1,k.2⟩,fun k => ⟨⟨k.2.1,k.1⟩,k.2.2⟩⟩

theorem no_waiver (h : History) (a : Bool) (p : Term) (m : Means) :
    owed h a p (excludes m) ↔ due received h a ∧ ¬p m := by
  exact ⟨fun k => ⟨k.1,fun u => k.2 _ u rfl⟩,fun k => ⟨k.1,fun _ u e => k.2 ((show _ = m from e) ▸ u)⟩⟩

theorem power : due received (transition 2) false ∧
    ¬ owed (transition 2) false danger submit ∧ owed (transition 2) false danger ransom := by
  have d := (Comparison.strong received).2.2.2
  exact ⟨d,fun k => k.2 resistance rfl rfl, d,test.1.2⟩

def risk (cash cost reserve : Nat) : Term :=
  fun m => m = resistance ∨ m = funds ∧ cash < cost + reserve

theorem affordable (cash cost reserve : Nat) :
    owed original true (risk cash cost reserve) ransom ↔ cost + reserve ≤ cash := by
  unfold ransom
  rw [no_waiver]
  simp [risk,inherited.2.1]

-- Separate the commanded party's undertaking from the attacker's license.
inductive Clause | payment | permission | surrender deriving DecidableEq
def restraint : Clause → Term
  | .payment => ransom
  | .permission => fun _ => False
  | .surrender => submit
def pledge (terms : Clause → Prop) (m : Means) :=
  ∃ c, terms c ∧ restraint c m
def granted (terms : Clause → Prop) := terms .permission
def package (terms : Clause → Prop) :=
  owed original true danger (pledge terms)

theorem clause_limit (terms : Clause → Prop) :
    package terms ↔ ¬terms .surrender := by
  constructor
  · exact fun k t => k.2 _ rfl ⟨.surrender,t,rfl⟩
  · intro h
    refine ⟨inherited.2.1,?_⟩
    rintro m a ⟨c,b,f⟩
    have e : m = resistance := a
    subst m
    cases c with
    | payment => cases (show resistance = funds from f)
    | permission => exact f
    | surrender => exact h b

theorem permit :
    ∃ terms, granted terms ∧ package terms ∧
      granted (fun c => terms c ∨ c = .surrender) ∧
      ¬package (fun c => terms c ∨ c = .surrender) := by
  refine ⟨fun c => c = .permission, rfl,(clause_limit _).mpr ?_,.inl rfl,?_⟩
  · intro e; cases e
  · exact fun h => (clause_limit _).mp h (.inr rfl)

-- Identified objects, before any possible substitution of cash.
def titleDue (h : History) (a : Bool) (p t : Term)
    (assigned : Nat → Prop) (coin : Nat) :=
  owed h a p t ∧ ¬assigned coin

theorem free_asset (h : History) (a : Bool) (p t : Term)
    (assigned : Nat → Prop) (coin : Nat) (available : ¬assigned coin)
    (ok : compatible p t) :
    titleDue h a p t assigned coin ↔ due received h a := by
  simp [titleDue,available,safe_terms h a p t ok]

theorem first_title (n cash : Nat) (rich : 10 ≤ cash) :
    titleDue original true (risk cash 1 3) ransom (fun _ => False) n ∧
    ¬titleDue original true (risk cash 1 3) ransom (· = n) n ∧
    titleDue original true (risk cash 1 3) ransom (· = n) (n+1) := by
  have a := (affordable cash 1 3).mpr (by omega)
  exact ⟨⟨a,id⟩,fun k => k.2 rfl,a,Nat.succ_ne_self n⟩

end Revision

end Philosophy.Arguments.Covenants
end
