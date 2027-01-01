module

public import Philosophy.Arguments.Miracles.Reconstruction

/-!
# Hume — Miracles and testimony

Does the observed affirmative testimony warrant assent to the reported event?
-/

@[expose] public section
namespace Philosophy.Arguments.Miracles

namespace Comparison
open Reconstruction

abbrev Assent := Nat → Nat → Channel → Prop
def joint : Assent := fun p q c => q*c.alarm < p*c.slots
def post : Assent := fun p q c => Credible (reported p q c)
def pool (c : Channel) (n : Nat) : Channel where
  slots := c.slots^n
  hit := c.hit^n
  alarm := c.alarm^n
  boundedHit := Nat.pow_le_pow_left c.boundedHit _
  boundedAlarm := Nat.pow_le_pow_left c.boundedAlarm _
  positive := Nat.pow_pos c.positive

def usual : Channel := ⟨10,9,1,by decide,by decide,by decide⟩
def sure : Channel := ⟨10,10,1,by decide,by decide,by decide⟩
def sensitive : Channel := ⟨1000,990,9,by decide,by decide,by decide⟩
def rumor : Channel := ⟨1000,990,15,by decide,by decide,by decide⟩
def vector (a : Assent) (i j k l m n o r : Prop) :=
  (a 1 9 usual ↔ i) ∧ (a 1 9 sure ↔ j) ∧ (a 1 99 feeble ↔ k) ∧
  (a 1 99 sensitive ↔ l) ∧ (a 1 99 rumor ↔ m) ∧
  (a 1 95 (pool usual 2) ↔ n) ∧ (a 1 95 (pool usual 3) ↔ o) ∧
  (a 1 95 usual ↔ r)

theorem first :
    vector joint True True True True False True True False ∧
    vector post False True False True False False True False := by
  unfold vector joint post Credible reported
  decide

theorem gap (p q : Nat) (c : Channel) :
    (post p q c → joint p q c) ∧
    (joint p q c ∧ ¬ post p q c ↔
      p*c.hit ≤ q*c.alarm ∧ q*c.alarm < p*c.slots) := by
  unfold joint post
  rw [maxim]
  have k := Nat.mul_le_mul_left p c.boundedHit
  omega

theorem hearing (p q : Nat) (c : Channel) (n : Nat) :
    reported p q (pool c n) = series ⟨p,q⟩ c n := (product_rule ..).symm

theorem compatible :
    ∀ c ∈ [usual,sure,feeble,sensitive,rumor,pool usual 2,pool usual 3],
      c.alarm > 0 ∧ c.hit > c.alarm := by
  simp [usual,sure,feeble,sensitive,rumor,pool]

def adjusted (c : Channel) (h : c.alarm < c.hit) : Channel :=
  ⟨c.hit + c.alarm, c.hit, c.alarm, by omega, by omega, by omega⟩

theorem normalization (p q : Nat) (c : Channel) :
    (post p q c ↔ c.alarm*(p+q) < p*(c.hit+c.alarm)) ∧
    (c.hit + c.alarm = c.slots → (Rarer p q c ↔ post p q c)) ∧
    (∀ h, Rarer p q (adjusted c h) ↔ post p q c) := by
  have eq : post p q c ↔ c.alarm*(p+q) < p*(c.hit+c.alarm) := by
    unfold post
    rw [maxim,Nat.mul_add,Nat.mul_add,Nat.mul_comm c.alarm p,Nat.mul_comm c.alarm q]
    omega
  exact ⟨eq,fun h => by unfold Rarer; rw [← h]; exact eq.symm,fun _ => eq.symm⟩

theorem revised :
    vector Rarer False False True True False True True False ∧
    vector post False True False True False False True False ∧
    vector joint True True True True False True True False := by
  exact ⟨by unfold vector Rarer; decide,first.2,first.1⟩

theorem necessity_of_symmetry (c : Channel) (h : 0 < c.alarm) :
    (∀ p q, 0 < p → (Rarer p q c ↔ post p q c)) ↔
      c.hit + c.alarm = c.slots := by
  refine ⟨?_,fun eq p q _ => (normalization p q c).2.1 eq⟩
  intro all
  have upper : ¬Rarer c.alarm c.hit c := by
    rw [all _ _ h,post,maxim,Nat.mul_comm]
    exact Nat.lt_irrefl _
  have lower : ¬post c.alarm (c.slots-c.alarm) c := by
    rw [← all _ _ h,Rarer,Nat.add_sub_of_le c.boundedAlarm]
    exact Nat.lt_irrefl _
  rw [post,maxim,Nat.mul_comm (c.slots-c.alarm)] at lower
  rw [Rarer] at upper
  have k := c.boundedAlarm
  have a := Nat.le_of_not_gt (fun r => upper (Nat.mul_lt_mul_of_pos_left r h))
  have b := Nat.le_of_not_gt (fun r => lower (Nat.mul_lt_mul_of_pos_left r h))
  omega

theorem pool_break (c : Channel) (h : 0 < c.alarm) (t : c.alarm < c.hit)
    (s : c.hit + c.alarm = c.slots) :
    (∀ p q, Rarer p q c ↔ post p q c) ∧
    Rarer (pool c 2).alarm (pool c 2).hit (pool c 2) ∧
    ¬ post (pool c 2).alarm (pool c 2).hit (pool c 2) := by
  refine ⟨fun _ _ => (normalization _ _ c).2.1 s,?_,?_⟩
  · unfold Rarer
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos h)
    simp only [pool,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,← s,Nat.mul_add,Nat.add_mul]
    have m := Nat.mul_pos h (Nat.lt_trans h t)
    omega
  rw [post,maxim,Nat.mul_comm]
  exact Nat.lt_irrefl _

theorem eventual (p q n : Nat) (c : Channel) (hp : 0 < p) (t : c.alarm < c.hit)
    (many : c.alarm*q < n) :
    post p q (pool c n) ∧ joint p q (pool c n) := by
  have a : post p q (pool c n) := by
    rw [post,hearing]
    exact eventually p q c hp t n many
  exact ⟨a,(gap _ _ _).1 a⟩

theorem sufficient (p q n : Nat) (c : Channel) (hp : 0 < p) (t : c.alarm < c.hit)
    (many : c.alarm*(p+q) < n) :
    Rarer p q (pool c n) ∧ post p q (pool c n) ∧ joint p q (pool c n) := by
  have k := (eventual _ _ _ c hp t many).2
  rw [joint,Nat.mul_comm (p+q)] at k
  exact ⟨k,eventual _ _ _ c hp t
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left q p)) many)⟩
end Comparison

end Philosophy.Arguments.Miracles
end
