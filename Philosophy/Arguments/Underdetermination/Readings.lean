module

public import Philosophy.Arguments.Underdetermination.Reconstruction

/-!
# Duhem and Quine — Underdetermination

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Underdetermination

/-!
## Alternative premises

Can ordering the same controls differently discriminate under wiring drift?
-/

namespace Alternatives
open Reconstruction
variable {n : Nat}

def once (a : Fin n → Bool) :=
  ∀ i j k, i < j → j < k → a i = a j ∨ a j = a k

def schedule (q : Fin n → Probe) (limit : (Fin n → Bool) → Prop) :
    Model Bool (Fin n → Bool) (Fin n) Bool where
  allowed _ := limit
  predict t a i := meter.predict t (a i) (q i)

def middle (i : Fin 3) := if i = 1 then Probe.signal else Probe.zero
def late (i : Fin 3) := if i = 2 then Probe.signal else Probe.zero
def run (q : Fin n → Probe) (t : Bool) := Fits (schedule q once) t (fun _ => True)

theorem control (q : Fin n → Probe) : run q false (fun _ => false) := by
  refine ⟨fun _ => false, fun _ _ _ _ _ => Or.inl rfl, ?_⟩
  intro i _
  simp [schedule, meter]
  cases q i <;> rfl

theorem ordered :
    ¬ run middle true (fun _ => false) ∧ run late true (fun _ => false) ∧
    Fits (schedule middle (fun _ => True)) true (fun _ => True) (fun _ => false) := by
  refine ⟨?_, ⟨fun i => decide (i = 2), ?_, ?_⟩,
    ⟨fun i => decide (i = 1), trivial, ?_⟩⟩
  · rintro ⟨a, bounded, h⟩
    have left : a 0 = false := h 0 trivial
    have right : a 2 = false := h 2 trivial
    have mid : (true ^^ a 1) = false := h 1 trivial
    rcases bounded 0 1 2 (by decide) (by decide) with e | e
    · rw [← e, left] at mid; contradiction
    · rw [e, right] at mid; contradiction
  · unfold schedule once; decide
  · unfold Agrees; decide
  · unfold Agrees; decide

theorem ambiguous : ¬ Identifies (schedule middle once) (fun _ => True) := by
  intro unique
  exact Bool.false_ne_true (unique false true (fun i => decide (i ≠ 0))
    ⟨fun i => decide (i ≠ 0), by unfold schedule once; decide, by unfold Agrees; decide⟩
    ⟨fun i => decide (i = 2), by unfold schedule once; decide, by unfold Agrees; decide⟩)

def alternating (i : Fin 4) := if i.val % 2 = 1 then Probe.signal else Probe.zero

theorem four : Identifies (schedule alternating once) (fun _ => True) := by
  rintro t u d ⟨a, ba, ha⟩ ⟨b, bb, hb⟩
  have switch (v : Fin 4 → Bool) (one : once v) :
      (v 0 = v 1 ∨ v 1 = v 2) ∧ (v 1 = v 2 ∨ v 2 = v 3) ∧
      (v 0 = v 1 ∨ v 1 = v 3) :=
    ⟨one 0 1 2 (by decide) (by decide), one 1 2 3 (by decide) (by decide),
     one 0 1 3 (by decide) (by decide)⟩
  have eq (i : Fin 4) := (ha i trivial).trans (hb i trivial).symm
  have e0 : a 0 = b 0 := eq 0
  have e1 : (t ^^ a 1) = (u ^^ b 1) := eq 1
  have e2 : a 2 = b 2 := eq 2
  have e3 : (t ^^ a 3) = (u ^^ b 3) := eq 3
  have sa := switch a ba
  have sb := switch b bb
  clear eq ha hb ba bb
  generalize a 0 = a0, a 1 = a1, a 2 = a2, a 3 = a3,
    b 0 = b0, b 1 = b1, b 2 = b2, b 3 = b3 at *
  subst b0 b2
  cases t <;> cases u <;> first | rfl | skip
  all_goals revert sa sb e1 e3; revert a0 a1 a2 a3 b1 b3; decide

end Alternatives

/-!
## Boundary case

Can two equally concise descriptions of one failed experiment recommend opposite repairs?
-/

namespace Boundary
open Reconstruction
variable {I K : Type} [DecidableEq K]

-- A change to one auxiliary affects its entire class of tests.
def system (kind : I → K) : Model Bool (List K) I Bool :=
  ⟨fun _ _ => True,fun t repairs i => t ^^ decide (kind i ∈ repairs)⟩
def zeros (_ : I) := false

theorem coverage (kind : I → K) (S : I → Prop) (r : List K) :
    Agrees S ((system kind).predict true r) zeros ↔
    ∀ i, S i → kind i ∈ r := by
  simp [Agrees,system,zeros]

theorem coexist (kind : I → K) (S : I → Prop) (r : List K)
    (cover : ∀ i, S i → kind i ∈ r) :
    Fits (system kind) true S zeros ∧ Fits (system kind) false S zeros :=
  ⟨⟨r,trivial,(coverage kind S r).mpr cover⟩,
    ⟨[],trivial,by simp [Agrees,system,zeros]⟩⟩

def prefersNew (kind : I → K) (S : I → Prop) (switchCost : Nat) :=
  ∀ r, Agrees S ((system kind).predict true r) zeros → switchCost < r.length

theorem threshold (kind : I → K) (S : I → Prop) (c : Nat)
    (classes : List K) (nd : classes.Nodup)
    (exactClasses : ∀ k, k ∈ classes ↔ ∃ i, S i ∧ kind i = k) :
    prefersNew kind S c ↔ c < classes.length := by
  constructor
  · intro h
    exact h classes ((coverage _ _ _).mpr (fun i hi => (exactClasses _).mpr ⟨i,hi,rfl⟩))
  · intro price r good
    have sub : classes ⊆ r := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := (exactClasses k).mp hk
      exact (coverage _ _ _).mp good i hi
    exact Nat.lt_of_lt_of_le price (nd.length_le_of_subset sub)

inductive Statement | signal | straight | zeroProbe | signalAgain
open Statement
def endures (t a : Bool) : Statement → Bool
  | signal => t
  | straight => !a
  | zeroProbe => !(meter.predict t a .zero)
  | signalAgain => !(!t)
def count (claims : List Statement) (t a : Bool) :=
  claims.countP (fun c => !(endures t a c))

def loss (theory aux : Nat) (t a : Bool) :=
  (if t then 0 else theory) + (if a then aux else 0)
def choose (cost : Bool → Bool → Nat) (S : Probe → Prop) (t : Bool) :=
  ∃ a, Agrees S (meter.predict t a) zeros ∧
    ∀ u b, Agrees S (meter.predict u b) zeros → cost t a ≤ cost u b

theorem exact_repair (t a : Bool) :
    Agrees (onlyProbe .signal) (meter.predict t a) zeros ↔ a = t := by
  simp [Agrees,onlyProbe,meter,zeros]
  grind

theorem choice (cost : Bool → Bool → Nat) (t : Bool) :
    choose cost (onlyProbe .signal) t ↔ cost t t ≤ cost (!t) (!t) := by
  constructor
  · rintro ⟨a,h,best⟩
    have := (exact_repair _ _).mp h
    subst a
    exact best _ _ ((exact_repair _ _).mpr rfl)
  · intro h
    refine ⟨t,(exact_repair _ _).mpr rfl,?_⟩
    intro u b fits
    have := (exact_repair _ _).mp fits
    subst b
    cases t <;> cases u <;> simp_all

theorem repetitions :
    (∀ t a, endures t a straight = endures t a zeroProbe ∧
      endures t a signal = endures t a signalAgain) ∧
    (∀ t, choose (count [signal,straight]) (onlyProbe .signal) t) ∧
    (∀ t, choose (count [signal,straight,zeroProbe]) (onlyProbe .signal) t ↔ t = false) ∧
    (∀ t, choose (count [signal,straight,signalAgain]) (onlyProbe .signal) t ↔ t = true) := by
  simp only [choice]
  decide

theorem weighting (p q : Nat) :
    (choose (loss p q) (onlyProbe .signal) true ↔ q ≤ p) ∧
    (choose (loss p q) (onlyProbe .signal) false ↔ p ≤ q) := by
  simp [choice,loss]

theorem control (cost : Bool → Bool → Nat) (t : Bool) :
    choose cost (fun _ => True) t ↔ t = false := by
  have determine (u a : Bool) (h : Agrees (fun _ => True) (meter.predict u a) zeros) :
      u = false ∧ a = false := by
    have e := h .zero trivial
    have f := h .signal trivial
    simp [meter,zeros] at e f
    grind
  constructor
  · rintro ⟨a,h,_⟩
    exact (determine t a h).1
  · rintro rfl
    refine ⟨false,?_,?_⟩
    · intro x _
      cases x <;> rfl
    · intro u b h
      obtain ⟨rfl,rfl⟩ := determine u b h
      exact Nat.le_refl _

theorem shared_repair :
    (∀ t, Fits (system (fun _ : Bool => false)) t (fun _ => True) zeros) ∧
    ¬prefersNew (fun _ : Bool => false) (fun _ => True) 1 ∧
    (∀ t, Fits (system (fun x : Bool => x)) t (fun _ => True) zeros) ∧
    prefersNew (fun x : Bool => x) (fun _ => True) 1 := by
  have left := coexist (fun _ : Bool => false) (fun _ => True) [false] (by simp)
  have right := coexist (fun x : Bool => x) (fun _ => True) [false,true] (by simp)
  refine ⟨fun t => by cases t; exact left.2; exact left.1,?_,
    fun t => by cases t; exact right.2; exact right.1,?_⟩
  · intro h
    exact Nat.lt_irrefl 1 (h [false] ((coverage _ _ _).mpr (by simp)))
  · apply (threshold _ _ _ [false,true] (by decide) ?_).mpr (by decide)
    intro k
    cases k <;> simp

-- Keep either the signal or the orientation as the first coordinate.
def code (keep t a : Bool) := (if keep then t else a, meter.predict t a .signal)
def decode (keep : Bool) (z : Bool × Bool) : Bool × Bool :=
  if keep then (z.1,z.1 ^^ z.2) else (z.1 ^^ z.2,z.1)
def edits (u v : Bool × Bool) :=
  (if u.1 = v.1 then 0 else 1) + (if u.2 = v.2 then 0 else 1)
def recoded (keep t a : Bool) := edits (code keep true false) (code keep t a)
def carried (cost : Bool → Bool → Nat) (keep t a : Bool) :=
  let pair := decode keep (code keep t a)
  cost pair.1 pair.2

theorem coordinates (k : Bool) :
    (∀ t a, decode k (code k t a) = (t,a)) ∧
    (∀ t a, code k (decode k (t,a)).1 (decode k (t,a)).2 = (t,a)) ∧
    (∀ t, choose (recoded k) (onlyProbe .signal) t ↔ t = k) := by
  simp only [choice]
  cases k <;> decide

theorem transport_costs (cost : Bool → Bool → Nat) (k : Bool) :
    carried cost k = cost ∧
    ∀ S t, choose (carried cost k) S t ↔ choose cost S t := by
  have h : carried cost k = cost := by
    funext t a
    simp [carried,(coordinates k).1]
  exact ⟨h,by rw [h]; simp⟩

end Boundary

/-!
## Related arguments

If Foucault's comparison could rule out the particle hypothesis, would that establish the
mechanical wave theory?
-/

namespace Exchange
open Reconstruction

structure Ratio where
  a : Nat
  b : Nat
  up : 0 < a
  down : 0 < b

def Equal (x y : Ratio) := x.a*y.b = x.b*y.a
def Slow (x : Ratio) := x.a < x.b
def Dense (x : Ratio) := x.b < x.a

def one : Ratio := ⟨1,1,by decide,by decide⟩
def square (n : Ratio) : Ratio :=
  ⟨n.a*n.a,n.b*n.b,Nat.mul_pos n.up n.up,Nat.mul_pos n.down n.down⟩

def reciprocal (n : Ratio) : Ratio := ⟨n.b,n.a,n.down,n.up⟩
def revised (n c : Ratio) : Ratio :=
  ⟨n.a*c.b,n.b*c.a,Nat.mul_pos n.up c.down,Nat.mul_pos n.down c.up⟩

theorem original (n v : Ratio) (high : Dense n) (low : Slow v) : ¬ Equal v n := by
  intro e
  have a := Nat.mul_lt_mul_of_pos_right low n.down
  have b := Nat.mul_lt_mul_of_pos_left high v.down
  exact (Nat.ne_of_lt (Nat.lt_trans a b)) e

theorem required (n c : Ratio) :
    Slow (revised n c) ↔ n.a*c.b < n.b*c.a := Iff.rfl

theorem exact_ratio (n c : Ratio) :
    Equal (revised n c) (reciprocal n) ↔ Equal c (square n) := by
  simp only [Equal,revised,reciprocal,square]
  rw [eq_comm]
  ac_nf

theorem accommodation (n : Ratio) (high : Dense n) :
    ¬ Slow (revised n one) ∧ Slow (revised n (square n)) ∧
    Equal (revised n (square n)) (reciprocal n) := by
  refine ⟨?_,?_,(exact_ratio ..).mpr (Nat.mul_comm ..)⟩
  · simpa [Slow,revised,one] using Nat.not_lt_of_ge (Nat.le_of_lt high)
  rw [required]
  simp only [square]
  calc
    _ = n.a*n.b*n.b := (Nat.mul_assoc ..).symm
    _ < n.a*n.b*n.a := Nat.mul_lt_mul_of_pos_left high (Nat.mul_pos n.up n.down)
    _ = _ := by ac_rfl

inductive Theory where | emission | vibration | electric
  deriving DecidableEq
open Theory
inductive Probe where | order (n : Ratio) | exactV (n : Ratio) | extra
open Probe
abbrev Code := Theory → Bool
abbrev Correction := Ratio → Ratio

def velocity (t : Theory) (k : Correction) (n : Ratio) :=
  if t = emission then revised n (k n) else reciprocal n

def optics (wide : Prop) (permitted : Correction → Prop) (code : Code) :
    Model Theory Correction Probe Prop where
  allowed t k := (t = electric → wide) ∧ (t = emission → permitted k)
  predict t k
    | order n => Slow (velocity t k n)
    | exactV n => Equal (velocity t k n) (reciprocal n)
    | extra => code t = true

def classic (k : Correction) := k = fun _ => one
def uniform (k : Correction) := ∃ c, k = fun _ => c

def record (code : Code) (p : Probe) : Prop := (optics True classic code).predict vibration square p
def on (p : Probe) (x : Probe) := x = p
def speeds (x : Probe) := x ≠ extra

variable (code : Code) (wide : Prop) (permitted : Correction → Prop)

theorem rival (t : Theory) (ht : t ≠ emission) (ok : t = electric → wide) :
    Fits (optics wide permitted code) t speeds (record code) := by
  refine ⟨square,⟨ok,fun h => (ht h).elim⟩,?_⟩
  intro p m
  cases p <;> simp [record,optics,velocity,ht,speeds] at m ⊢

theorem test (n : Ratio) (high : Dense n) :
    Fits (optics wide permitted code) emission (on (order n)) (record code) ↔
      ∃ k, permitted k ∧ n.a*(k n).b < n.b*(k n).a := by
  have p : record code (order n) := high
  constructor
  · rintro ⟨k,h,d⟩
    exact ⟨k,h.2 rfl,Eq.mpr (d _ rfl) p⟩
  rintro ⟨k,h,r⟩
  refine ⟨k,⟨(fun x => by cases x),fun _ => h⟩,?_⟩
  rintro _ rfl
  exact propext ⟨fun _ => p,fun _ => r⟩

theorem denied (n : Ratio) (high : Dense n) :
    ¬Fits (optics wide classic code) emission (on (order n)) (record code) := by
  rw [test _ _ _ _ high]
  rintro ⟨k,h,e⟩
  unfold classic at h
  subst k
  exact (accommodation n high).1 e

theorem complete (n : Ratio) (high : Dense n) (t : Theory) :
    Fits (optics wide classic code) t (on (order n)) (record code) ↔
      t = vibration ∨ (wide ∧ t = electric) := by
  constructor
  · intro h
    cases t
    · exact (denied _ _ n high h).elim
    · exact .inl rfl
    obtain ⟨_,h,_⟩ := h
    exact .inr ⟨h.1 rfl,rfl⟩
  rintro (rfl|⟨w,rfl⟩)
  · exact testing_more _ (on (order n)) speeds (fun _ r => by cases r; simp [speeds]) _ _
      (rival _ _ _ vibration (by decide) (fun h => by cases h))
  exact testing_more _ (on (order n)) speeds (fun _ r => by cases r; simp [speeds]) _ _
    (rival _ _ _ electric (by decide) (fun _ => w))

theorem one_law (n : Ratio) :
    Slow (revised n (square n)) ↔ Dense n := by
  rw [required]
  simp only [square]
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm n.b n.a, Nat.mul_lt_mul_left
    (Nat.mul_pos n.up n.down)]
  exact Iff.rfl

theorem adaptive (h : permitted square) :
    Fits (optics wide permitted code) emission speeds (record code) := by
  refine ⟨square,⟨(fun x => by cases x),fun _ => h⟩,?_⟩
  intro p hp
  cases p with
  | order n => exact propext (one_law n)
  | exactV n => exact propext ⟨fun _ => Nat.mul_comm ..,fun _ =>
      (exact_ratio ..).mpr (Nat.mul_comm ..)⟩
  | extra => exact (hp rfl).elim

def low : Ratio := ⟨2,1,by decide,by decide⟩
def high : Ratio := ⟨3,1,by decide,by decide⟩
def comparison (p : Probe) := p = exactV low ∨ p = exactV high

theorem fixed_fails :
    ¬Fits (optics wide uniform code) emission comparison (record code) := by
  apply (refutation_iff ..).mpr
  intro k h
  obtain ⟨c,rfl⟩ := h.2 rfl
  have z : ¬ (Equal c (square low) ∧ Equal c (square high)) := by
    have := c.down
    simp [Equal,square,low,high]
    omega
  by_cases a : Equal c (square low)
  · refine ⟨exactV high,.inr rfl,fun e => z ⟨a,(exact_ratio ..).mp ?_⟩⟩
    exact Eq.mpr e (Nat.mul_comm ..)
  refine ⟨exactV low,.inl rfl,fun e => a ((exact_ratio ..).mp ?_)⟩
  exact Eq.mpr e (Nat.mul_comm ..)

def directOnly (ns : List Ratio) (p : Probe) := ∃ n ∈ ns, p = order n

theorem finite_orders (ns : List Ratio) (h : ∀ n ∈ ns, Dense n) :
    Fits (optics wide uniform code) emission (directOnly ns) (record code) := by
  have bound : ∃ k, ∀ i ∈ ns, i.a ≤ k := by
    clear h
    induction ns with
    | nil => exact ⟨0,by simp⟩
    | cons x t ih =>
      obtain ⟨k,m⟩ := ih
      refine ⟨x.a+k,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|f
      · exact Nat.le_add_right _ _
      exact Nat.le_trans (m _ f) (Nat.le_add_left _ _)
  obtain ⟨k,covers⟩ := bound
  let c : Ratio := ⟨k+1,1,Nat.succ_pos _,by decide⟩
  refine ⟨fun _ => c,⟨(fun e => by cases e),fun _ => ⟨c,rfl⟩⟩,?_⟩
  rintro _ ⟨i,m,rfl⟩
  refine propext ⟨fun _ => h _ m,fun _ => ?_⟩
  change i.a*1 < i.b*(k+1)
  rw [Nat.mul_one]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (covers i m))
    (by simpa using Nat.mul_le_mul_right (k+1) i.down)

def Reversible (k : Correction) :=
  ∀ n, Equal (revised (reciprocal n) (k (reciprocal n))) (reciprocal (revised n (k n)))

theorem symmetry :
    Reversible square ∧ Reversible (fun _ => one) ∧
    ∀ c, Reversible (fun _ => c) → c.a = c.b := by
  refine ⟨fun n => ?_,fun n => ?_,?_⟩
  · simp only [Equal,reciprocal,revised,square]
    ac_rfl
  · simp [Equal,reciprocal,revised,one,Nat.mul_comm]
  intro c h
  have z := h one
  simp [Equal,one,reciprocal,revised] at z
  rcases Nat.lt_trichotomy c.a c.b with p|p|p
  · exact (Nat.ne_of_lt (Nat.mul_self_lt_mul_self p)) z.symm |>.elim
  · exact p
  exact (Nat.ne_of_lt (Nat.mul_self_lt_mul_self p)) z |>.elim

theorem reverse_control (n : Ratio) (d : Dense n) :
    ¬ Fits (optics wide (fun k => uniform k ∧ Reversible k) code) emission
      (on (order n)) (record code) ∧
    Fits (optics wide Reversible code) emission speeds (record code) := by
  refine ⟨?_,adaptive _ _ _ symmetry.1⟩
  rw [test _ _ _ n d]
  rintro ⟨_,⟨⟨c,rfl⟩,h⟩,e⟩
  rw [symmetry.2.2 c h,Nat.mul_lt_mul_right c.down] at e
  exact Nat.not_lt_of_ge (Nat.le_of_lt d) e

theorem reverse_at (n c : Ratio) :
    Equal (revised (reciprocal n) c) (reciprocal (revised n c)) ↔ c.a = c.b := by
  simp only [Equal,revised,reciprocal]
  rw [show n.b * c.b * (n.a * c.b) = n.a*n.b*(c.b*c.b) by ac_rfl,
      show n.a * c.a * (n.b * c.a) = n.a*n.b*(c.a*c.a) by ac_rfl,
      Nat.mul_right_inj (Nat.ne_of_gt (Nat.mul_pos n.up n.down))]
  constructor
  · intro h
    rcases Nat.lt_trichotomy c.a c.b with p|p|p
    · exact (Nat.ne_of_lt (Nat.mul_self_lt_mul_self p)) h.symm |>.elim
    · exact p
    exact (Nat.ne_of_lt (Nat.mul_self_lt_mul_self p)) h |>.elim
  intro e; rw [e]

def allTests (_ : Probe) := True

theorem narrow_result :
    (∀ t, Fits (optics False classic code) t (on (order low)) (record code) ↔
      t = vibration) ∧
    (∀ t, Fits (optics True classic code) t (on (order low)) (record code) ↔
      t ≠ emission) := by
  have d : Dense low := by unfold Dense low; decide
  constructor <;> intro t <;> rw [complete _ _ low d] <;> cases t <;> simp

theorem extended (t : Theory) :
    Fits (optics True classic code) t allTests (record code) ↔
      t ≠ emission ∧ code t = code vibration := by
  constructor
  · intro k
    have n := (narrow_result code).2 t |>.mp
      (testing_more _ _ allTests (fun _ _ => trivial) _ _ k)
    obtain ⟨_,_,g⟩ := k
    have a : (code t = true) = (code vibration = true) := g extra trivial
    exact ⟨n,by cases h : code t <;> cases k : code vibration <;> simp [h,k] at a ⊢⟩
  rintro ⟨n,e⟩
  refine ⟨square,⟨fun _ => trivial,fun h => (n h).elim⟩,?_⟩
  intro p _
  cases p <;> simp [optics,record,velocity,n,e]

theorem detection :
    Identifies (optics True classic code) allTests ↔ code vibration ≠ code electric := by
  constructor
  · intro h eq
    have v := (extended code vibration).mpr ⟨by decide,rfl⟩
    have e := (extended code electric).mpr ⟨by decide,eq.symm⟩
    cases h _ _ _ v e
  intro neq
  have s (t : Theory) (d : Probe → Prop) (k : Fits (optics True classic code) t allTests d) :
      (d (order low) ↔ t ≠ emission) ∧ (d extra ↔ code t = true) := by
    obtain ⟨a,b,h⟩ := k
    rw [← h (order low) trivial,← h extra trivial]
    refine ⟨?_,Iff.rfl⟩
    cases t
    · rw [show a = _ from b.2 rfl]
      simp [optics,velocity,Slow,revised,low,one]
    · simp [optics,velocity,Slow,reciprocal,low]
    simp [optics,velocity,Slow,reciprocal,low]
  intro t u d k r
  have e := (s t d k).1.symm.trans (s u d r).1
  have f := (s t d k).2.symm.trans (s u d r).2
  cases t <;> cases u <;> simp_all

def periodic : Code
  | emission => false
  | _ => true

def electrical : Code
  | electric => true
  | _ => false

theorem contrast :
    periodic emission ≠ periodic vibration ∧
    Fits (optics True classic periodic) electric allTests (record periodic) ∧
    ¬ Identifies (optics True classic periodic) allTests ∧
    Identifies (optics True classic electrical) allTests ∧
    Fits (optics True Reversible electrical) emission allTests (record electrical) ∧
    ¬ Identifies (optics True Reversible electrical) allTests := by
  have g : Fits (optics True Reversible electrical) emission allTests (record electrical) := by
    obtain ⟨k,h,d⟩ := adaptive electrical True Reversible symmetry.1
    refine ⟨k,h,?_⟩
    intro p _
    cases p with
    | extra => rfl
    | order n => exact d _ (by simp [speeds])
    | exactV n => exact d _ (by simp [speeds])
  have v : Fits (optics True Reversible electrical) vibration allTests (record electrical) :=
    ⟨square,⟨fun _ => trivial,fun _ => symmetry.1⟩,fun _ _ => rfl⟩
  exact ⟨by decide,(extended _ _).mpr ⟨by decide,rfl⟩,
    fun h => (detection _).mp h rfl,(detection _).mpr (by decide),g,
    fun h => by cases h _ _ _ g v⟩

def quick (c : Ratio) := Dense (revised low c)
def contrary (_ : Probe) := False

theorem opposite :
    (∀ t, Fits (optics True uniform code) t (on (order low)) contrary ↔ t = emission) ∧
    (∃ c d, ¬Equal c d ∧ quick c ∧ quick d ∧
      Agrees (on (order low)) ((optics True uniform code).predict emission (fun _ => c)) contrary ∧
      Agrees (on (order low)) ((optics True uniform code).predict emission (fun _ => d)) contrary) := by
  have r (c : Ratio) (h : quick c) :
      Agrees (on (order low)) ((optics True uniform code).predict emission (fun _ => c)) contrary := by
    rintro _ rfl
    exact propext ⟨fun z => Nat.not_lt_of_ge (Nat.le_of_lt h) z,False.elim⟩
  have a : quick one := by unfold quick Dense; decide
  have b : quick (reciprocal low) := by unfold quick Dense; decide
  refine ⟨?_,one,reciprocal low,by unfold Equal; decide,a,b,r _ a,r _ b⟩
  intro t
  constructor
  · rintro ⟨k,_,g⟩
    by_cases e : t = emission
    · exact e
    have s : (optics True uniform code).predict t k (order low) := by
      simp [optics,velocity,e,Slow,reciprocal,low]
    exact False.elim (Eq.mp (g _ rfl) s)
  rintro rfl
  exact ⟨fun _ => one,⟨fun _ => trivial,fun _ => ⟨one,rfl⟩⟩,r _ a⟩

def compose (n m : Ratio) : Ratio :=
  ⟨n.a*m.a,n.b*m.b,Nat.mul_pos n.up m.up,Nat.mul_pos n.down m.down⟩

theorem path (n m : Ratio) :
    Equal (revised (compose n m) (square (compose n m)))
      (compose (revised n (square n)) (revised m (square m))) := by
  simp only [compose,Equal,square,revised]
  ac_rfl

theorem crossed_record :
    (∃ k, uniform k ∧
      Agrees (on (exactV low)) ((optics wide uniform code).predict emission k) (record code)) ∧
    (∃ k, uniform k ∧
      Agrees (on (exactV high)) ((optics wide uniform code).predict emission k) (record code)) ∧
    ¬ Fits (optics wide uniform code) emission comparison (record code) := by
  have oneFit (n : Ratio) : ∃ k, uniform k ∧
      Agrees (on (exactV n)) ((optics wide uniform code).predict emission k) (record code) := by
    refine ⟨fun _ => square n,⟨square n,rfl⟩,?_⟩
    rintro _ rfl
    exact propext ⟨fun _ => Nat.mul_comm ..,fun _ =>
      (exact_ratio ..).mpr (Nat.mul_comm ..)⟩
  exact ⟨oneFit _,oneFit _,fixed_fails code wide⟩

end Exchange

end Philosophy.Arguments.Underdetermination
end
