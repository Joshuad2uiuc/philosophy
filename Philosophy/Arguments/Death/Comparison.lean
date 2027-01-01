module

public import Philosophy.Arguments.Death.Reconstruction

/-!
# Epicurus — Why death is nothing to us

Do the stated circumstances give some reason now for this particular fear or concern about
one's own future?
-/

@[expose] public section
namespace Philosophy.Arguments.Death

namespace Comparison
open Reconstruction

structure Future where
  life : Life
  available : List (List Int) := []
structure Evidence where
  actual : Future
  live : List Future := []
inductive Focus where | atDate (t : Nat) | beingDead | missedGoods deriving DecidableEq
open Focus
inductive Standard where | sensory | broad | precise | risk deriving DecidableEq
open Standard

def hurts (l : Life) (t : Nat) :=
  (experience l t).any (fun x => decide (x < 0))
def better (w : Future) := w.available.any (fun t => decide (0 < t.sum))
def response (m : Standard) (w : Future) : Focus → Bool
  | atDate t => hurts w.life t
  | beingDead => (m == broad) && better w
  | missedGoods => m != sensory && better w
def reason (m : Standard) (e : Evidence) (f : Focus) :=
  response m e.actual f || (m == risk && e.live.any (fun v => response m v f))

theorem coincide (l : Life) (t : Nat) :
    hurts l t = true ↔ Pain Eq l (fun j => j = t) := by
  simp [hurts,Pain]
  cases experience l t <;> simp [Option.any]

theorem no_later (l : Life) : ¬ Pain Eq l (dead l) ∧
    (∀ t, dead l t → hurts l t = false) := by
  exact ⟨epicurus Eq _ (pain_sensory _) (fun _ _ h => Nat.le_of_eq h) l,
    fun t d => by simp [hurts,absence l t d]⟩

theorem explains_loss (w : Future) :
    better w = true ↔ ∃ t, t ∈ w.available ∧ Loss total w.life (extend w.life t) := by
  simp [better,loss_iff]

theorem mismatch (w : Future) :
    (response broad w beingDead = true ∧ response precise w beingDead = false) ↔
      ∃ t, t ∈ w.available ∧ Loss total w.life (extend w.life t) :=
  by rw [← explains_loss]; simp [response]

theorem no_prospect (e : Evidence) : reason risk e beingDead = false := by
  simp [reason,response]

theorem criterion (e : Evidence) (f : Focus) :
    (reason risk e f = true ∧ reason precise e f = false) ↔
      response precise e.actual f = false ∧
        ∃ w, w ∈ e.live ∧ response precise w f = true := by
  have eq (w : Future) : response risk w f = response precise w f := by cases f <;> rfl
  simp only [reason,eq]
  simp
  grind

def ordinary : Future := {life := ⟨0,[0]⟩}
def endPain : Future := {life := ⟨0,[-1]⟩}
def anxious : Future := {life := ⟨-1,[0]⟩}
def dentist : Future := {life := ⟨0,[0,-1]⟩}
def loss : Future := {ordinary with available := [[1,1]]}
def burden : Future := {ordinary with available := [[-1,-1]]}
def fixed (v : Future) : Evidence := ⟨v,[]⟩
def uncertain : Evidence := ⟨ordinary,[endPain]⟩

theorem shared_cases (m : Standard) :
    reason m (fixed ordinary) beingDead = false ∧
    reason m (fixed endPain) (atDate 1) = true ∧
    reason m (fixed endPain) beingDead = false ∧
    reason m (fixed anxious) beingDead = false ∧
    reason m (fixed dentist) (atDate 1) = false ∧
    reason m (fixed burden) missedGoods = false := by cases m <;> decide

theorem divergence (m : Standard) :
    (reason m uncertain (atDate 1) = true ↔ m = risk) ∧
    (reason m (fixed loss) missedGoods = true ↔ m ≠ sensory) ∧
    (reason m (fixed loss) beingDead = true ↔ m = broad) := by cases m <;> decide

theorem controls :
    hurts anxious.life 0 = true ∧ hurts dentist.life 2 = true ∧
    better loss = true ∧ (∀ t, ¬ WorseAt loss.life (extend loss.life [1,1]) t) ∧
    (∀ e : Evidence, ∃ w, w ∈ e.actual :: e.live) :=
  ⟨rfl,rfl,rfl,(deprivation _ _ (by decide)).2.2,fun e => ⟨e.actual,by simp⟩⟩

structure Inquiry (W : Type) where
  actual : W
  conceivable : List W
  supports : W → Bool
  forecast : W → Future
  focus : W → Focus

def warranted {W : Type} (i : Inquiry W) :=
  i.conceivable.any (fun w => i.supports w && response precise (i.forecast w) (i.focus w))

def actualHarm {W : Type} (i : Inquiry W) :=
  response precise (i.forecast i.actual) (i.focus i.actual)

theorem prospect {W : Type} (i : Inquiry W) :
    warranted i = true ↔ ∃ w, w ∈ i.conceivable ∧ i.supports w = true ∧
      response precise (i.forecast w) (i.focus w) = true := by
  simp [warranted]

theorem none_dead {W : Type} (i : Inquiry W) (h : ∀ w, i.focus w = beingDead) :
    warranted i = false := by
  simp [warranted,h,response]

def faithful (e : Evidence) (f : Focus) : Inquiry Future :=
  ⟨e.actual,e.actual :: e.live,fun _ => true,id,fun _ => f⟩

theorem recovers (e : Evidence) (f : Focus) :
    warranted (faithful e f) = reason risk e f := by
  have eq (w : Future) : response risk w f = response precise w f := by cases f <;> rfl
  simp [warranted,faithful,reason,eq]

def treatment (bad : Bool) : Future := {life := ⟨-1,[if bad then -1 else 0]⟩}
def dentalInquiry (actual : Bool) (consistent : Bool → Bool) : Inquiry Bool :=
  ⟨actual,[false,true],consistent,treatment,fun _ => atDate 1⟩

theorem signals (actual : Bool) (consistent : Bool → Bool) :
    warranted (dentalInquiry actual consistent) = consistent true ∧
    actualHarm (dentalInquiry actual consistent) = actual ∧
    hurts (treatment actual).life 0 = true := by
  cases actual <;> simp [warranted,dentalInquiry,treatment,response,actualHarm,hurts,experience,scores,Option.any]

theorem mistaken :
    warranted (dentalInquiry false (!·)) = false ∧
    warranted (dentalInquiry false (fun _ => true)) = true ∧
    warranted (dentalInquiry true (fun _ => true)) = true ∧
    (warranted (dentalInquiry true (!·)) = false ∧
      actualHarm (dentalInquiry true (!·)) = true) := by decide

def postponed (fixedDay : Bool) : Inquiry Bool :=
  ⟨false,[false,true],fun _ => true,
    fun later => if later then {life := ⟨0,[-1,0]⟩} else ordinary,
    fun later => atDate (if later && !fixedDay then 2 else 1)⟩

theorem accident :
    warranted (postponed true) = true ∧
    warranted (postponed false) = false ∧
    (postponed true).forecast = (postponed false).forecast := ⟨rfl,rfl,rfl⟩

theorem restored :
    warranted (faithful (fixed ordinary) beingDead) = false ∧
    warranted (faithful (fixed endPain) (atDate 1)) = true ∧
    warranted (faithful (fixed endPain) beingDead) = false ∧
    warranted (faithful (fixed anxious) beingDead) = false ∧
    warranted (faithful (fixed dentist) (atDate 1)) = false ∧
    warranted (faithful uncertain (atDate 1)) = true ∧
    warranted (faithful (fixed loss) missedGoods) = true ∧
    warranted (faithful (fixed loss) beingDead) = false ∧
    warranted (faithful (fixed burden) missedGoods) = false := by
  simp only [recovers]
  decide

end Comparison

end Philosophy.Arguments.Death
end
