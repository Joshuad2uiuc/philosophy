module

public import Philosophy.Arguments.Underdetermination.Reconstruction

/-!
# Duhem and Quine — Underdetermination

Does a zero live reading count against the signal hypothesis, even when one can blame the
wiring?
-/

@[expose] public section
namespace Philosophy.Arguments.Underdetermination

namespace Comparison

open Reconstruction
structure Prior where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def positive (w : Prior) := 0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧ 0 < w.d
def data (cal : Option Bool) (q : Probe) :=
  match q with
  | .signal => false
  | .zero => cal.getD false
def tested (cal : Option Bool) (q : Probe) := q = .signal ∨ cal ≠ none
def eliminate (cal : Option Bool) := ¬Fits meter true (tested cal) (data cal)
def support (w : Prior) (cal : Option Bool) : Nat × Nat :=
  (if cal = some false then 0 else w.b, if cal = some true then 0 else w.c)
def lower (w : Prior) (cal : Option Bool) :=
  (support w cal).1 * (w.c + w.d) < (support w cal).2 * (w.a + w.b)
def prefer (w : Prior) (cal : Option Bool) := (support w cal).1 < (support w cal).2

theorem wiring (t r : Bool) (cal : Option Bool) :
    Agrees (tested cal) (meter.predict t r) (data cal) ↔
      t = r ∧ (cal = none ∨ cal = some r) := by
  have e : (∀ q : Probe, tested cal q → meter.predict t r q = data cal q) ↔
     meter.predict t r .signal = false ∧
       (cal ≠ none → meter.predict t r .zero = cal.getD false) := by
    constructor
    · exact fun h => ⟨h _ (.inl rfl),fun n => h .zero (.inr n)⟩
    · rintro ⟨a,b⟩ q h
      cases q with
      | signal => exact a
      | zero => exact b (h.resolve_left (by simp))
  unfold Agrees
  rw [e]
  cases t <;> cases r <;> rcases cal with _|(_|_) <;> decide

theorem which (cal : Option Bool) (t : Bool) :
    Fits meter t (tested cal) (data cal) ↔ cal = none ∨ cal = some t := by
  constructor
  · rintro ⟨r,_,h⟩
    obtain ⟨e,k⟩ := (wiring _ _ _).mp h
    rwa [e]
  · exact fun h => ⟨t,trivial,(wiring _ _ _).mpr ⟨rfl,h⟩⟩

theorem margins (w : Prior) (h : positive w) (cal : Option Bool) :
    ((support w cal).1 ≠ 0 ↔ Fits meter true (tested cal) (data cal)) ∧
    ((support w cal).2 ≠ 0 ↔ Fits meter false (tested cal) (data cal)) ∧
    0 < (support w cal).1 + (support w cal).2 := by
  rw [which, which]
  unfold positive at h
  rcases cal with _|(_|_) <;> simp [support] <;> omega

theorem rule (w : Prior) :
    lower w none ↔ w.b*w.d < w.c*w.a := by
  simp [lower,support,Nat.mul_add,Nat.mul_comm w.b w.c]
  omega

theorem elimination :
    ¬eliminate none ∧ eliminate (some false) ∧ ¬eliminate (some true) := by
  simp [eliminate,which]

theorem control (w : Prior) (h : positive w) :
    lower w (some false) ∧ prefer w (some false) ∧
    ¬lower w (some true) ∧ ¬prefer w (some true) := by
  have c := h.2.2.1
  have t := Nat.mul_pos c (Nat.add_pos_left h.1 w.b)
  simp [lower,prefer,support,c,t]

theorem comparison :
    let x := Prior.mk 3 1 3 1
    let y := Prior.mk 27 9 3 1
    let z := Prior.mk 1 1 1 1
    let u := Prior.mk 1 3 9 27
    let v := Prior.mk 1 1 9 9
    let d := Prior.mk 10 5 1 4
    (lower x none ∧ prefer x none) ∧
    (lower y none ∧ ¬prefer y none) ∧
    (¬lower z none ∧ ¬prefer z none) ∧
    (¬lower u none ∧ prefer u none) ∧
    (¬lower v none ∧ prefer v none) ∧
    (¬lower d none ∧ ¬prefer d none) ∧
    positive x ∧ positive y ∧ positive z ∧ positive u ∧ positive v ∧ positive d := by
  simp [lower,prefer,positive,support]

def independent (t s n r : Nat) : Prior := ⟨t*n,t*r,s*n,s*r⟩

theorem factor (t s n r : Nat) (ht : 0 < t) (hs : 0 < s) :
    lower (independent t s n r) none ↔ r < n := by
  rw [rule]
  change t*r*(s*r) < s*n*(t*n) ↔ r < n
  rw [show t*r*(s*r) = t*s*(r*r) by ac_rfl,show s*n*(t*n) = t*s*(n*n) by ac_rfl]
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt h
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul e e)))
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (by
      have q : 0 < n := Nat.zero_lt_of_lt h
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt h))
        (Nat.mul_lt_mul_of_pos_left h q)) (Nat.mul_pos ht hs)

def marginal (w : Prior) := (w.a+w.b,w.c+w.d,w.a+w.c,w.b+w.d)
theorem dependence :
    let x := Prior.mk 10 5 1 4
    let y := Prior.mk 7 8 4 1
    marginal x = marginal y ∧ x.b+x.d < x.a+x.c ∧ positive x ∧ positive y ∧
    ¬lower x none ∧ lower y none ∧ ¬prefer x none ∧ ¬prefer y none ∧
    x.a*x.c < x.b*x.d := by
  simp [marginal,positive,lower,prefer,support]

theorem equal_prior (w : Prior) (p : positive w) (e : w.a+w.b=w.c+w.d) :
    (lower w none ↔ prefer w none) ∧ (lower w none ↔ w.b+w.d < w.a+w.c) := by
  have h : 0 < w.c+w.d := Nat.add_pos_left p.2.2.1 _
  simp only [lower,prefer,support,e,reduceCtorEq,↓reduceIte]
  rw [Nat.mul_lt_mul_right h]
  omega

theorem strong_reliability (w : Prior) (p : positive w)
    (signal : w.a+w.b < w.a+w.c) (absent : w.c+w.d < w.a+w.c) :
    lower w none ∧ prefer w none := by
  have h : w.b < w.c := by omega
  have k : w.d < w.a := by omega
  exact ⟨(rule w).mpr (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h p.2.2.2)
    (Nat.mul_lt_mul_of_pos_left k p.2.2.1)), by simpa [prefer,support]⟩

theorem impact (w : Prior) (cal : Option Bool) :
    lower w cal ↔ (support w cal).1 * ((w.a+w.b)+(w.c+w.d)) <
      (w.a+w.b) * ((support w cal).1+(support w cal).2) := by
  unfold lower
  rw [Nat.mul_comm (w.a+w.b),Nat.mul_add _ (w.a+w.b) (w.c+w.d),Nat.add_mul]
  omega

end Comparison

end Philosophy.Arguments.Underdetermination
end
