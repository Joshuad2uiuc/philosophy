module

public import Philosophy.Arguments.Miracles.Reconstruction

/-!
# Hume — Miracles and testimony

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Miracles

/-!
## Alternative premises

Do five positive reports count the same when some are copies?
-/

namespace Alternatives
open Reconstruction
def heard (m : Mass) (c : Channel) : List Nat → Mass
  | [] => m
  | _ :: more => let rest := heard m c more
                 reported rest.yes rest.no c

def total (copies : List Nat) := copies.length + copies.sum
def prior : Mass := ⟨1,9999⟩
theorem roots (m : Mass) (c : Channel) (xs : List Nat) :
    heard m c xs = series m c xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp [heard, h, series]

theorem five_utterances :
    total [0,0,0,0,0] = total [3,0] ∧
    heard prior witness [3,0] = heard prior witness [1,2] ∧
    Credible (heard prior witness [0,0,0,0,0]) ∧ ¬ Credible (heard prior witness [1,2]) := by
  refine ⟨rfl,rfl,five_reports.2.1,?_⟩
  unfold Credible
  decide

def afterPattern (m : Mass) (pattern : Channel) :=
  reported m.yes m.no pattern

theorem neutral_pattern (m : Mass) (pattern : Channel) (same : pattern.hit = pattern.alarm)
    (pos : 0 < pattern.hit) : Credible (afterPattern m pattern) ↔ Credible m := by
  rw [majority, majority]
  change m.no * pattern.alarm < m.yes * pattern.hit ↔ m.no < m.yes
  rw [← same]
  exact ⟨Nat.lt_of_mul_lt_mul_right, fun h => Nat.mul_lt_mul_of_pos_right h pos⟩

def many : Channel := ⟨10,1,9,by decide,by decide,by decide⟩
theorem proliferation :
    let m := heard prior witness [3,0,0,0,0]
    Credible m ∧ ¬ Credible (afterPattern m many) ∧ Credible (afterPattern m witness) := by
  simp only [Credible, afterPattern, heard, reported, prior, many, witness]
  decide
end Alternatives

/-!
## Boundary case

Do independent, individually confirming reports suffice to overcome low prior odds?
-/

namespace Boundary
open Reconstruction

def sequence (q : Nat) (c : Nat → Channel) : Nat → Mass
  | 0 => ⟨1,q⟩
  | n+1 => reported (sequence q c n).yes (sequence q c n).no (c n)

def weak (n : Nat) : Channel :=
  ⟨2*((n+2)*(n+2)),(n+2)*(n+2),(n+1)*(n+3),by grind,by grind,by grind⟩

def stronger (n : Nat) : Channel :=
  ⟨2*(n+2),n+2,n+1,by omega,by omega,by omega⟩

theorem favorable (n : Nat) :
    (weak n).alarm < (weak n).hit ∧ (stronger n).alarm < (stronger n).hit := by
  unfold weak stronger
  dsimp
  grind

theorem weak_product (q n : Nat) :
    q*(n+2)*(sequence q weak n).yes = 2*(n+1)*(sequence q weak n).no := by
  induction n with
  | zero => simp [sequence]; grind
  | succ n ih =>
    rw [sequence]
    simp only [reported,weak]
    grind

theorem strong_product (q n : Nat) :
    q*(sequence q stronger n).yes = (n+1)*(sequence q stronger n).no := by
  induction n with
  | zero => simp [sequence]
  | succ n ih =>
    rw [sequence]
    simp only [reported,stronger]
    grind

theorem never (q n : Nat) (prior : 2 ≤ q) : ¬ Credible (sequence q weak n) := by
  intro h
  have bad := (majority _).mp h
  have eq := weak_product q n
  have a := Nat.mul_lt_mul_of_pos_left bad (show 0 < 2*(n+1) by omega)
  have b := Nat.mul_le_mul_right ((sequence q weak n).yes)
    (Nat.mul_le_mul_right (n+2) prior)
  grind

theorem strong_threshold (q n : Nat) (pos : 0 < q) :
    Credible (sequence q stronger n) ↔ q ≤ n := by
  have live : 0 < (sequence q stronger n).no := by
    induction n with
    | zero => exact pos
    | succ n ih => exact Nat.mul_pos ih (show 0 < n+1 by omega)
  rw [majority,← Nat.mul_lt_mul_left pos,strong_product]
  exact ⟨fun h => by have := (Nat.mul_lt_mul_right live).mp h; omega,
    fun h => (Nat.mul_lt_mul_right live).mpr (by omega)⟩

theorem fixed (q : Nat) (c : Channel) (n : Nat) :
    sequence q (fun _ => c) n = series ⟨1,q⟩ c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sequence,series,ih]

theorem revisit :
    Credible (sequence 9999 (fun _ => witness) 5) ∧
    ¬ Credible (sequence 9999 weak 5) ∧
    (∀ n, Credible (sequence 9999 stronger n) ↔ 9999 ≤ n) :=
  ⟨(fixed _ _ _).symm ▸ five_reports.2.1,never _ _ (by decide),
    fun n => strong_threshold _ _ (by decide)⟩

theorem repeat_start (q n : Nat) (many : (weak 0).alarm*q < n) :
    Credible (sequence q (fun _ => weak 0) n) := by
  rw [fixed]
  exact eventually _ _ _ (by decide) (favorable 0).1 _ many

def cause (n : Nat) (miracle natural : Nat) : Mass :=
  ⟨miracle*witness.hit^n,natural*witness.hit^n+9998*witness.alarm^n⟩

theorem common (n : Nat) : ¬ Credible (cause n 1 1) := by
  rw [majority]
  unfold cause
  dsimp
  omega

theorem distinguish :
    Credible (series ⟨2,9998⟩ witness 5) ∧ ¬ Credible (cause 5 1 1) ∧
    Credible (cause 5 2 1) := by
  exact ⟨by rw [series_threshold]; decide,common _,by rw [majority]; decide⟩

end Boundary

/-!
## Related arguments

When does testimony to a rival miracle count like a direct denial of the first?
-/

namespace Exchange
open Reconstruction

structure Table where
  a : Nat
  b : Nat
  both : Nat
  neither : Nat

def first (u : Table) : Mass := ⟨u.a + u.both,u.b + u.neither⟩
def other (u : Table) : Mass := ⟨u.b + u.both,u.a + u.neither⟩

/-- The report is 1 + t times as likely when the reported proposition is true.
All four weights are multiplied on the same scale. -/
def hearing (u : Table) (t : Nat) : Table :=
  ⟨u.a,u.b+t*u.b,u.both+t*u.both,u.neither⟩
def direct (u : Table) (t : Nat) : Mass :=
  ⟨(first u).yes,(first u).no+t*(first u).no⟩

def weaker (p q : Mass) := p.yes*q.no < q.yes*p.no
def equal (p q : Mass) := p.yes*q.no = q.yes*p.no

theorem rival_support (u : Table) (t : Nat) (h : 0 < t)
    (p : 0 < (other u).yes) (q : 0 < (other u).no) :
    weaker (other u) (other (hearing u t)) := by
  change (other u).yes*(other u).no < (other (hearing u t)).yes*(other u).no
  apply Nat.mul_lt_mul_of_pos_right _ q
  have pos := Nat.mul_pos h p
  simp [other,hearing,Nat.mul_add] at pos ⊢
  omega

theorem impact (u : Table) (t : Nat) (h : 0 < t) :
    weaker (first (hearing u t)) (first u) ↔ u.both * u.neither < u.a * u.b := by
  have left : (first (hearing u t)).yes = (first u).yes + t * u.both :=
    Nat.add_assoc .. |>.symm
  have right : (first (hearing u t)).no = (first u).no + t * u.b := by
    simp [first,hearing,Nat.add_right_comm]
  unfold weaker
  rw [left,right,Nat.add_mul,Nat.mul_add,Nat.add_lt_add_iff_left,
    Nat.mul_assoc,Nat.mul_left_comm (first u).yes t,Nat.mul_lt_mul_left h]
  simp only [first,Nat.mul_add,Nat.add_mul]
  omega

theorem exclusive (a b d t : Nat) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    weaker (first (hearing ⟨a,b,0,d⟩ t)) (first ⟨a,b,0,d⟩) := by
  rw [impact _ _ ht]
  simpa using Nat.mul_pos ha hb

theorem missing (u : Table) (t : Nat) :
    (direct u t).yes * (first (hearing u t)).no +
      ((first u).yes * (t*u.neither) + (t*u.both) * (direct u t).no) =
    (first (hearing u t)).yes * (direct u t).no := by
  have recast : (direct u t).no = (first (hearing u t)).no + t*u.neither := by
    simp [direct,first,hearing,Nat.mul_add]
    omega
  have yes : (first (hearing u t)).yes = (first u).yes + t*u.both :=
    (Nat.add_assoc ..).symm
  rw [yes,Nat.add_mul,← Nat.add_assoc]
  change (first u).yes * _ + _ + _ = _
  rw [← Nat.mul_add,← recast]

theorem express (u : Table) (t : Nat) (h : 0 < t)
    (p : 0 < (first u).yes) (q : 0 < (first u).no) :
    (equal (direct u t) (first (hearing u t)) ↔ u.both = 0 ∧ u.neither = 0) ∧
    (weaker (direct u t) (first (hearing u t)) ↔ 0 < u.both ∨ 0 < u.neither) := by
  have pos : 0 < (direct u t).no := Nat.lt_of_lt_of_le q (Nat.le_add_right ..)
  have iffEq : equal (direct u t) (first (hearing u t)) ↔ u.both = 0 ∧ u.neither = 0 := by
    unfold equal
    rw [← missing]
    constructor
    · intro z
      by_cases x : 0 < u.both
      · have := Nat.mul_pos (Nat.mul_pos h x) pos
        omega
      by_cases y : 0 < u.neither
      · have := Nat.mul_pos p (Nat.mul_pos h y)
        omega
      omega
    rintro ⟨x,y⟩
    simp [x,y]
  refine ⟨iffEq,?_⟩
  unfold equal at iffEq
  unfold weaker
  have := missing u t
  omega

def afterA (u : Table) (n : Nat) : Table :=
  ⟨u.a*9^n,u.b,u.both*9^n,u.neither⟩

theorem same_risk (u : Table) (n t : Nat) (h : 0 < t) :
    weaker (first (hearing (afterA u n) t)) (first (afterA u n)) ↔
    weaker (first (hearing u t)) (first u) := by
  rw [impact _ _ h,impact _ _ h]
  simp only [afterA]
  rw [Nat.mul_right_comm,Nat.mul_right_comm u.a,Nat.mul_lt_mul_right (Nat.pow_pos (by decide))]

theorem bridge (u : Table) (n : Nat) :
    first (afterA u n) = series (first u) witness n := by
  unfold first
  rw [product_rule]
  simp [afterA,witness,Nat.add_mul]

def merge (x y : Table) : Table :=
  ⟨x.a+y.a,x.b+y.b,x.both+y.both,x.neither+y.neither⟩

def total (m : Mass) := m.yes + m.no

def opposed (x y : Table) :=
  0 < total (first x) ∧ 0 < total (first y) ∧
  weaker ⟨total (first x), total (first y)⟩ ⟨(first x).yes,(first y).yes⟩ ∧
  weaker ⟨(other x).yes,(other y).yes⟩ ⟨total (first x),total (first y)⟩

def reportA (u : Table) : Mass :=
  ⟨9*(first u).yes + (first u).no, (first u).yes + 9*(first u).no⟩

theorem report_sign (u : Table) (t : Nat) :
    weaker (reportA (hearing u t)) (reportA u) ↔
    weaker (first (hearing u t)) (first u) := by
  unfold weaker reportA
  generalize first (hearing u t) = x
  generalize first u = y
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  simp only [Nat.mul_comm y.yes x.yes,Nat.mul_comm y.yes x.no,
    Nat.mul_comm y.no x.yes,Nat.mul_comm y.no x.no,
    Nat.mul_left_comm x.yes 9,Nat.mul_left_comm x.no 9,
    Nat.mul_left_comm y.yes 9,Nat.mul_left_comm y.no 9]
  omega

def splitA : Table := ⟨4,1,0,5⟩
def splitB : Table := ⟨1,4,0,5⟩
def joinedA : Table := ⟨3,0,1,6⟩
def joinedB : Table := ⟨0,3,1,6⟩

theorem component :
    opposed splitA splitB ∧ opposed joinedA joinedB ∧
    first splitA = first joinedA ∧ other splitA = other joinedA ∧
    first splitB = first joinedB ∧ other splitB = other joinedB ∧
    weaker (first (hearing (merge splitA splitB) 8)) (first (merge splitA splitB)) ∧
    weaker (first (merge joinedA joinedB)) (first (hearing (merge joinedA joinedB) 8)) ∧
    weaker (reportA (hearing (merge splitA splitB) 8)) (reportA (merge splitA splitB)) ∧
    weaker (reportA (merge joinedA joinedB)) (reportA (hearing (merge joinedA joinedB) 8)) := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> simp only [opposed,weaker] <;> decide

theorem cross (a b c d : Nat) (ab : a < b) (cd : c < d) :
    b*c + a*d < b*d + a*c := by
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_lt ab
  obtain ⟨j,eq'⟩ := Nat.exists_eq_add_of_lt cd
  rw [eq,eq']
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

abbrev size (x : Table) := total (first x)
abbrev yesA (x : Table) := (first x).yes
abbrev yesB (x : Table) := (other x).yes

def separate (x : Table) := yesA x * yesB x = x.both * size x

theorem transfer (x y : Table) (h : opposed x y) (hx : separate x) (hy : separate y) :
    weaker (first (hearing (merge x y) 8)) (first (merge x y)) := by
  have a : yesA y * size x < yesA x * size y := by
    rw [Nat.mul_comm (yesA y)]
    exact h.2.2.1
  have b : yesB x * size y < yesB y * size x := by
    rw [Nat.mul_comm (yesB y)]
    exact h.2.2.2
  have mid : x.both*size y + y.both*size x < yesA x*yesB y + yesA y*yesB x := by
    apply Nat.lt_of_mul_lt_mul_left (a := size x * size y)
    rw [Nat.mul_add,Nat.mul_add]
    have l : size x * size y * (x.both * size y) =
        (yesA x * size y) * (yesB x * size y) := by
      calc
        _ = x.both * size x * (size y * size y) := by ac_rfl
        _ = _ := by rw [← show yesA x * yesB x = _ from hx]; ac_rfl
    have r : size x * size y * (y.both * size x) =
        (yesA y * size x) * (yesB y * size x) := by
      calc
        _ = y.both * size y * (size x * size x) := by ac_rfl
        _ = _ := by rw [← show yesA y * yesB y = _ from hy]; ac_rfl
    rw [l,r]
    calc
      _ < (yesA x * size y)*(yesB y * size x)+(yesA y * size x)*(yesB x * size y) :=
        cross _ _ _ _ a b
      _ = _ := by ac_rfl
  rw [impact _ _ (by decide)]
  have gt : (x.both+y.both)*(size x+size y) < (yesA x+yesA y)*(yesB x+yesB y) := by
    unfold separate at hx hy
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  simp only [size,total,yesA,yesB,first,other,merge,Nat.add_mul,Nat.mul_add,Nat.mul_comm x.a x.both,Nat.mul_comm x.a y.both,Nat.mul_comm y.a x.both,Nat.mul_comm y.a y.both] at gt ⊢
  omega

theorem working :
    let x : Table := ⟨36,6,4,54⟩
    let y : Table := ⟨6,36,4,54⟩
    opposed x y ∧ separate x ∧ separate y ∧
    weaker (first (hearing (merge x y) 8)) (first (merge x y)) := by
  simp only [opposed,weaker,separate]
  decide

def weight (u : Table) (a b : Nat) := u.a*a + u.b*b + u.both*a*b + u.neither

def pro : Table := ⟨100,0,0,1⟩
def con : Table := ⟨0,100,0,1⟩

theorem uneven (k : Nat) :
    opposed pro con ∧ size pro = size con ∧
    weight pro 2 2 = weight con 2 2 ∧
    k * weight con (3*(k+1)) 2 < weight pro (3*(k+1)) 2 := by
  refine ⟨?_,rfl,rfl,?_⟩
  · simp only [opposed,weaker]
    decide
  simp [weight,pro,con]
  omega

theorem combined (u : Table) (n t : Nat) :
    first (hearing (afterA u n) t) = series (first (hearing u t)) witness n := by
  rw [← bridge]
  simp [first,hearing,afterA,Nat.add_mul,Nat.mul_assoc]

theorem fixed_rival (u : Table) (n t : Nat) (h : 0 < (first u).yes)
    (many : (first (hearing u t)).no < n) :
    Credible (first (hearing (afterA u n) t)) := by
  rw [combined]
  apply eventually _ _ witness _ (by decide)
  · simpa [witness,first] using many
  simp [first,hearing] at *
  omega

def distant : Table := ⟨1,1,0,9998⟩

theorem equal_voices (n : Nat) :
    ¬ Credible (first (hearing (afterA distant n) (9^n-1))) := by
  rw [majority]
  simp [first,hearing,afterA,distant]
  omega

theorem fifth :
    first distant = ⟨1,9999⟩ ∧
    ¬ Credible (first (hearing (afterA distant 4) 8)) ∧
    ¬ Credible (direct (afterA distant 4) 8) ∧
    Credible (first (afterA distant 5)) ∧
    Credible (first (hearing (afterA distant 5) 8)) ∧
    ¬ Credible (direct (afterA distant 5) 8) ∧
    ¬ Credible (first (hearing (afterA ⟨1,9999,0,0⟩ 5) 8)) := by
  refine ⟨rfl,?_⟩
  simp only [majority]
  decide

theorem neutral :
    let x : Table := ⟨27,3,5,45⟩
    let y : Table := ⟨3,27,5,45⟩
    opposed x y ∧ equal (first x) (first splitA) ∧ equal (other x) (other splitA) ∧
    equal (first y) (first splitB) ∧ equal (other y) (other splitB) ∧
    equal (first (merge x y)) (first (hearing (merge x y) 8)) ∧
    weaker (other (merge x y)) (other (hearing (merge x y) 8)) := by
  simp only [opposed,weaker,equal]
  decide

end Exchange

end Philosophy.Arguments.Miracles
end
