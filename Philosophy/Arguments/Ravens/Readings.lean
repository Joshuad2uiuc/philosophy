module

public import Philosophy.Arguments.Ravens.Reconstruction

/-!
# Hempel — The ravens paradox

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Ravens

/-!
## Alternative premises

Can one fixed population make a green nonraven confirm H jointly but disconfirm H when its
color alone is learned?
-/

namespace Alternatives
open Reconstruction
structure Row where
  green : Nat
  darkOther : Nat
  raven : Nat

def whole (h n : Row) : Joint :=
  ⟨h.green, h.darkOther + h.raven, n.green, n.darkOther + n.raven⟩
def restricted (h n : Row) : Joint :=
  ⟨h.green, h.darkOther, n.green, n.darkOther⟩
def H : Row := ⟨2,4,1⟩
def N : Row := ⟨1,0,6⟩

theorem same_leaf (h n : Row) :
    (whole h n).a = (restricted h n).a ∧ (whole h n).seen = (restricted h n).seen :=
  ⟨rfl,rfl⟩

theorem sign_change :
    Raises (whole H N) ∧ Lowers (restricted H N) ∧
    (whole H N).good = 7 ∧ (whole H N).total = 14 ∧
    (restricted H N).good = 6 ∧ (restricted H N).total = 7 ∧
    (whole H N).a = 2 ∧ (whole H N).seen = 3 := by
  unfold Raises Lowers
  decide

theorem required_imbalance (h n : Row) (gain : Raises (whole h n))
    (loss : Lowers (restricted h n)) : h.raven * n.green < h.green * n.raven := by
  rw [raises_iff] at gain
  simp only [whole, Nat.add_mul, Nat.mul_add] at gain
  simp only [Lowers, restricted, Joint.total, Joint.good, Joint.seen, Nat.add_mul,
    Nat.mul_add, Nat.mul_comm h.darkOther h.green] at loss
  omega

theorem local_verdict (C : Test Bool) (pos : Positive C) (eqv : Equivalent C) :
    ∀ k : Kind, C (fun i => isRaven (world .greenLeaf k i) = true)
      (fun i => isBlack (world .greenLeaf k i) = true) false := by
  intro k
  apply ravens pos eqv
  · exact Bool.noConfusion
  exact Bool.noConfusion
end Alternatives

/-!
## Boundary case

Can seeing only blackness support the claim that everything is black while undermining the
claim that every raven is black?
-/

namespace Boundary
open Reconstruction

abbrev Item := Bool × Bool
def bird (x : Item) := x.1 = true
def dark (x : Item) := x.2 = true
def known (E P : Item → Prop) := ∀ x, E x → P x
def localOK (E : Item → Prop) := known E (conforms bird dark)
def narrow (E : Item → Prop) :=
  known E (fun x => bird x ∧ dark x) ∨ known E (fun x => ¬dark x ∧ ¬bird x)
def wide (E : Item → Prop) :=
  ∃ P Q : Item → Prop, (∀ x, (P x → Q x) ↔ (bird x → dark x)) ∧
    known E (fun x => P x ∧ Q x)

theorem expansion (E : Item → Prop) : wide E ↔ localOK E := by
  constructor
  · rintro ⟨P,Q,e,h⟩ x ex
    exact (e x).mp (fun _ => (h x ex).2)
  · intro h
    exact ⟨fun _ => True,fun x => bird x → dark x,fun x =>
      ⟨fun f => f True.intro,fun f _ => f⟩,fun x ex => ⟨True.intro,h x ex⟩⟩

theorem transport (E : Item → Prop) (C : Test Item) (good : Positive C)
    (same : Equivalent C) (reject : NoViolation C) :
    known E (C bird dark) ↔ wide E := by
  rw [(unique_local_test C).mp ⟨good,same,reject⟩,expansion]
  rfl

def leaf (x : Item) := ¬dark x ∧ ¬bird x
def other (x : Item) := ¬bird x
def pale (x : Item) := ¬dark x

theorem reports : wide dark ∧ ¬narrow dark ∧ wide other ∧ ¬narrow other ∧
    ¬wide pale ∧ narrow leaf ∧ wide leaf := by
  simp only [expansion, localOK, known, narrow, conforms, leaf, other, pale, bird, dark]
  simp [Prod.forall, Bool.forall_bool]

def r : Item := (true,true)
def s : Item := (false,true)
def p : Item := (true,false)
def g : Item := (false,false)
abbrev Scene := List Item
def H (w : Scene) := w.all (fun x => !x.1 || x.2)
def K (w : Scene) := w.all Prod.snd
def good : Scene := [r,g,s,s]
def bad : Scene := [p,r,r,r]

theorem collision : localOK dark ∧ r ∈ bad ∧ dark r ∧
    p ∈ bad ∧ H bad = false ∧ H good = true := by
  refine ⟨(expansion dark).mp reports.1,?_⟩
  unfold dark
  decide

def table (W : List Scene) (A : Scene → Bool) (B E : Item → Bool) : Joint :=
  let count := fun (t e : Bool) =>
    ((W.filter (fun w => A w == t)).flatten.countP (fun x => B x && (E x == e)))
  ⟨count true true,count true false,count false true,count false false⟩

def anyItem (_ : Item) := true
def black (x : Item) := x.2
def isBird (x : Item) := x.1
def noBird (x : Item) := !x.1

theorem first :
    let w := [good,bad]
    let b := table w H anyItem black
    let t := table w H black isBird
    let u := table w H black noBird
    b = ⟨3,1,3,1⟩ ∧ Neutral b ∧
    t = ⟨1,2,3,0⟩ ∧ Lowers t ∧ u = ⟨2,1,0,3⟩ ∧ Raises u := by
  simp only [Neutral,Lowers,Raises]
  decide

theorem revised :
    let w := [s::good,s::bad]
    let b := table w H anyItem black
    let t := table w H black isBird
    let u := table w H black noBird
    b = ⟨4,1,4,1⟩ ∧ Neutral b ∧
    t = ⟨1,3,3,1⟩ ∧ Lowers t ∧ u = ⟨3,1,1,3⟩ ∧ Raises u := by
  simp only [Neutral,Lowers,Raises]
  decide

theorem implication (w : Scene) : K w = true → H w = true := by
  simp only [K,H,List.all_eq_true]
  intro k i hi
  simp [k i hi]

def three : List Scene := [[r,s,s,s,s],[r,g,g,g,g],[r,r,r,r,p]]

theorem weakening :
    let a := table three K anyItem black
    let b := table three H anyItem black
    a = ⟨5,0,5,5⟩ ∧ Raises a ∧ b = ⟨6,4,4,1⟩ ∧ Lowers b := by
  simp only [Lowers,Raises]
  decide

end Boundary

/-!
## Related arguments

If a black raven supports the law more than a green nonraven does, must both observations
support it at all?
-/

namespace Exchange
open Reconstruction

inductive Item where | leaf | raven | pale | shoe
  deriving DecidableEq
open Item
def bird : Item → Prop
  | raven | pale => True
  | _ => False
def black : Item → Prop
  | raven | shoe => True
  | _ => False

theorem judgment (C : Test Item) (h : Positive C ∧ Equivalent C ∧ NoViolation C) :
    C bird black leaf ∧ C bird black raven ∧ C bird black shoe ∧ ¬C bird black pale := by
  have l := ravens h.1 h.2.1 bird black leaf id id
  rw [(unique_local_test C).mp h] at l ⊢
  exact ⟨l,fun _ => trivial,fun _ => trivial,fun k => k trivial⟩

abbrev Weights := Item → Item → Nat
def Same (w : Weights) := ∀ i j, w i j = w j i
def Full (w : Weights) := ∀ i j, 0 < w i j
def sum (g : Item → Nat) := g leaf + g raven + g pale + g shoe

def law (x y : Item) := x ≠ pale ∧ y ≠ pale

theorem universal (x y : Item) :
    law x y ↔ (bird x → black x) ∧ (bird y → black y) := by
  cases x <;> cases y <;> simp [law,bird,black]

def good (w : Weights) (x : Item) := if x = pale then 0 else w x leaf + w x raven + w x shoe
def bad (w : Weights) (x : Item) := if x = pale then sum (w x) else w x pale

theorem actual (w : Weights) (x : Item) :
    good w x = sum (fun y => if x ≠ pale ∧ y ≠ pale then w x y else 0) ∧
    bad w x = sum (fun y => if x ≠ pale ∧ y ≠ pale then 0 else w x y) := by
  cases x <;> simp [good,bad,sum]

def report (w : Weights) (x : Item) : Joint :=
  ⟨good w x, sum (good w) - good w x, bad w x, sum (bad w) - bad w x⟩

theorem budget (w : Weights) (x : Item) :
    (report w x).good = sum (good w) ∧ (report w x).total = sum (good w) + sum (bad w) ∧
    (report w x).seen = sum (w x) := by
  have k (g : Item → Nat) : g x ≤ sum g := by cases x <;> unfold sum <;> omega
  have d : good w x + bad w x = sum (w x) := by
    cases x <;> simp [good,bad,sum] <;> omega
  have a := k (good w)
  have b := k (bad w)
  simp only [report,Joint.total,Joint.seen,Joint.good]
  omega

def family (k n : Nat) : Weights
  | leaf,leaf => 10*k-n
  | raven,raven => 3*k
  | shoe,shoe => 26*k+n
  | leaf,pale | pale,leaf => n
  | shoe,pale | pale,shoe => 6*k-n
  | _,_ => k

theorem symmetric (k n : Nat) (lo : 0 < n) (hi : n < 6*k) :
    Same (family k n) ∧ Full (family k n) ∧
    sum (family k n leaf) = 12*k ∧ sum (family k n raven) = 6*k ∧
    sum (family k n pale) = 8*k ∧ sum (family k n shoe) = 34*k ∧
    sum (good (family k n)) = 45*k ∧ sum (bad (family k n)) = 15*k := by
  refine ⟨?_,?_,?_⟩
  · intro i j; cases i <;> cases j <;> rfl
  · intro i j; cases i <;> cases j <;> simp [family] <;> omega
  simp [sum,good,bad,family]
  omega

def More (w : Weights) := good w leaf * bad w raven < good w raven * bad w leaf
def Equal (w : Weights) := good w leaf * bad w raven = good w raven * bad w leaf

def Matched (w : Weights) :=
  good w leaf * (bad w raven + bad w pale) = good w raven * (bad w leaf + bad w pale)

theorem comparative (w : Weights) (h : Matched w) (p : 0 < bad w pale) :
    More w ↔ good w raven < good w leaf := by
  have k : good w raven * bad w pale < good w leaf * bad w pale ↔ good w raven < good w leaf := Nat.mul_lt_mul_right p
  unfold More
  unfold Matched at h
  rw [Nat.mul_add,Nat.mul_add] at h
  omega

theorem examples :
    Raises (report (family 2 1) leaf) ∧ Raises (report (family 2 1) raven) ∧
      good (family 2 1) raven * bad (family 2 1) leaf <
        good (family 2 1) leaf * bad (family 2 1) raven ∧
    Raises (report (family 2 4) leaf) ∧ Equal (family 2 4) ∧
    Raises (report (family 2 5) leaf) ∧ More (family 2 5) ∧
    Neutral (report (family 2 6) leaf) ∧ More (family 2 6) ∧
    Lowers (report (family 2 8) leaf) ∧ More (family 2 8) ∧
    Matched (family 7 34) ∧ More (family 7 34) ∧ Lowers (report (family 7 34) leaf) := by
  simp only [Raises,Lowers,Neutral,Equal,More,Matched]
  decide

theorem rankings (k n : Nat) (lo : 0 < n) (hi : n < 6*k) :
    (Raises (report (family k n) leaf) ↔ n < 3*k) ∧
    (More (family k n) ↔ 2*k < n) ∧ Raises (report (family k n) raven) := by
  obtain ⟨_,_,a,b,_,_,c,d⟩ := symmetric k n lo hi
  have e : good (family k n) leaf = 12*k-n := by simp [good,family]; omega
  have f : good (family k n) raven = 5*k := by simp [good,family]; omega
  have h : 0 < k := by omega
  unfold Raises More
  rw [(budget _ leaf).1,(budget _ leaf).2.2,(budget _ leaf).2.1,
    (budget _ raven).1,(budget _ raven).2.2,(budget _ raven).2.1,a,b,c,d]
  simp only [show (report (family k n) leaf).a = 12*k-n from e,
    show (report (family k n) raven).a = 5*k from f,e,f]
  change _ ∧ ((12*k-n)*k < 5*k*n ↔ _) ∧ _
  rw [show 45*k + 15*k = 60*k by omega]
  simp only [← Nat.mul_assoc,Nat.mul_right_comm 5 k n,
    Nat.mul_right_comm 45 k 12,Nat.mul_right_comm 45 k 6,Nat.mul_lt_mul_right h]
  omega

def flipBird : Item → Item
  | leaf => pale
  | pale => leaf
  | raven => shoe
  | shoe => raven
def flipColor : Item → Item
  | leaf => shoe
  | shoe => leaf
  | raven => pale
  | pale => raven

def mix (base bonus : Nat) (i j : Item) := if flipBird i = j then base + bonus else base

theorem polarity (a b : Nat) :
    Same (mix a b) ∧ (∀ x, sum (mix a b x) = 4*a+b) ∧
    (∀ x y, mix a b (flipBird x) (flipBird y) = mix a b x y) ∧
    (∀ x y, mix a b (flipColor x) (flipColor y) = mix a b x y) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x; cases x <;> simp [sum,mix,flipBird] <;> omega
  · intro x y; cases x <;> cases y <;> rfl
  intro x y; cases x <;> cases y <;> rfl

theorem flips :
    (∀ x, sum (mix 1 4 x) = sum (mix 2 0 x)) ∧ Full (mix 1 4) ∧ Full (mix 2 0) ∧
    Lowers (report (mix 0 1) leaf) ∧ (report (mix 0 1) leaf).a = 0 ∧
    Lowers (report (mix 1 4) leaf) ∧ Raises (report (mix 1 4) raven) ∧
    Raises (report (mix 2 0) leaf) ∧ Equal (mix 2 0) := by
  refine ⟨fun i => ((polarity 1 4).2.1 i).trans ((polarity 2 0).2.1 i).symm,
    ?_,?_,?_⟩
  · intro x y; cases x <;> cases y <;> decide
  · intro x y; cases x <;> cases y <;> decide
  simp only [Lowers,Raises,Equal]
  decide

def Indifferent (w : Weights) := ∀ i j u v, (i = j ↔ u = v) → w i j = w u v
def diagonal (d o : Nat) (i j : Item) := if i = j then d else o

theorem relabel (w : Weights) :
    Indifferent w ↔ ∃ d o, w = diagonal d o := by
  constructor
  · intro h
    refine ⟨w leaf leaf,w leaf pale,?_⟩
    funext x y
    by_cases e : x = y
    · exact (h x y leaf leaf (by simp [e])).trans (by simp [diagonal,e])
    exact (h x y leaf pale (by simp [e])).trans (by simp [diagonal,e])
  rintro ⟨_,_,rfl⟩ i j u v e
  simp only [diagonal,e]

theorem conditional {w : Weights} (h : Indifferent w) (x : Item) (c : x ≠ pale) :
    3 * good w x = sum (good w) ∧ 4 * sum (w x) = sum (good w) + sum (bad w) := by
  obtain ⟨d,o,rfl⟩ := (relabel _).mp h
  cases x <;> simp [sum,good,bad,diagonal] at c ⊢ <;> omega

theorem nicod {w : Weights} (h : Indifferent w) (a : Full w) (x : Item) (c : x ≠ pale) :
    Raises (report w x) := by
  obtain ⟨g,t⟩ := conditional h x c
  have p : 0 < good w x := by
    simp [good,c]
    have := a x leaf
    omega
  have r : 0 < sum (w x) := by
    have := a x pale
    unfold sum
    omega
  unfold Raises
  rw [(budget _ _).1,(budget _ _).2.2,(budget _ _).2.1,← t,← g]
  change 3 * good w x * _ < good w x * _
  rw [Nat.mul_assoc,Nat.mul_left_comm (good w x) 4,Nat.mul_lt_mul_right (Nat.mul_pos p r)]
  decide

open Classical in
noncomputable def supports (w : Weights) (c : Item → Prop) (x : Item) :=
  sum (fun y => if c x ∧ c y then w x y else 0)
open Classical in
noncomputable def fails (w : Weights) (c : Item → Prop) (x : Item) :=
  sum (fun y => if c x ∧ c y then 0 else w x y)

def tallyOne (a b : Item → Nat) (x : Item) : Joint :=
  ⟨a x,sum a - a x,b x,sum b - b x⟩

noncomputable def distribution (w : Weights) (P Q : Item → Prop) :=
  tallyOne (supports w (fun i => P i → Q i)) (fails w (fun i => P i → Q i))

def bayes (w : Weights) : Test Item := fun p q x => Raises (distribution w p q x)

theorem invariance (w : Weights) : Equivalent (bayes w) := by
  intro p q r s e x
  have d : (fun i => p i → q i) = (fun i => r i → s i) := funext fun i => propext (e i)
  simp only [bayes,distribution,d]

theorem transport (w : Weights) :
    distribution w bird black = report w ∧
    distribution w (fun i => ¬black i) (fun i => ¬bird i) = report w := by
  have c : (fun i => bird i → black i) = (fun i => i ≠ pale) := by
    funext i; apply propext; cases i <;> simp [bird,black]
  have d : (fun i => ¬black i → ¬bird i) = (fun i => i ≠ pale) := by
    funext i; apply propext; cases i <;> simp [bird,black]
  have e : supports w (fun i => i ≠ pale) = good w := by
    funext i
    cases i <;> simp [supports,sum,good]
  have f : fails w (fun i => i ≠ pale) = bad w := by
    funext i
    cases i <;> simp [fails,sum,bad]
  simp only [distribution,c,d,e,f]
  exact ⟨rfl,rfl⟩

theorem diagnosis :
    Equivalent (bayes (mix 1 4)) ∧ ¬Positive (bayes (mix 1 4)) ∧
    bayes (mix 1 4) bird black raven ∧ ¬bayes (mix 1 4) bird black leaf := by
  have n : ¬bayes (mix 1 4) bird black leaf := by
    rw [bayes,(transport _).1]
    unfold Raises
    decide
  refine ⟨invariance _,fun p => n (ravens p (invariance _) _ _ _ id id),?_,n⟩
  rw [bayes,(transport _).1]
  unfold Raises
  decide

def darkReport (a b : Item → Nat) : Joint :=
  ⟨a raven + a shoe,a leaf + a pale,b raven + b shoe,b leaf + b pale⟩
def ink : Weights
  | leaf,leaf => 20
  | raven,pale | pale,raven => 10
  | _,_ => 1

theorem asymmetric_support :
    Same ink ∧ Full ink ∧
    (∀ x y, black x ∧ black y → law x y) ∧
    darkReport (supports ink black) (fails ink black) = ⟨4,0,13,36⟩ ∧
    darkReport (good ink) (bad ink) = ⟨6,22,11,14⟩ ∧
    Raises (darkReport (supports ink black) (fails ink black)) ∧
    Lowers (darkReport (good ink) (bad ink)) := by
  have h : darkReport (supports ink black) (fails ink black) = ⟨4,0,13,36⟩ := by
    simp [darkReport,supports,fails,black,ink,sum]
  refine ⟨?_,?_,?_,h,rfl,?_,?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y; cases x <;> cases y <;> decide
  · intro x y k
    exact (universal _ _).mpr ⟨fun _ => k.1,fun _ => k.2⟩
  · rw [h]; unfold Raises; decide
  unfold Lowers; decide

def iid (p : Item → Nat) (x y : Item) := p x * p y

theorem restores (p : Item → Nat) (pos : ∀ x, 0 < p x) :
    Same (iid p) ∧ Full (iid p) ∧ Equal (iid p) ∧
    Raises (darkReport (good (iid p)) (bad (iid p))) := by
  refine ⟨fun i j => Nat.mul_comm ..,fun i j => Nat.mul_pos (pos i) (pos j),?_,?_⟩
  · simp [Equal,good,bad,iid,← Nat.mul_add]
    ac_rfl
  let g := p leaf + p raven + p shoe
  have d : darkReport (good (iid p)) (bad (iid p)) =
      independent (p raven + p shoe) (p leaf) (p pale) g (p pale) := by
    simp [darkReport,good,bad,iid,g,independent,sum,Nat.mul_add,Nat.add_mul]
    constructor <;> ac_rfl
  rw [d,independent_raises]
  have := pos raven
  unfold g
  exact ⟨by omega,by omega,pos _⟩

end Exchange

end Philosophy.Arguments.Ravens
end
