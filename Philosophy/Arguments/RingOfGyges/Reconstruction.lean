module

public import Std

/-!
# Plato — The Ring of Gyges

If the ring guarantees secrecy, does caring first about the order of one’s soul rule out a
profitable theft?
-/

@[expose] public section
namespace Philosophy.Arguments.RingOfGyges

namespace Reconstruction

-- Distinguish a visible temptation from a temptation under the ring.
-- The owner picks whether to take the goods. An ordinary detection
-- loss can include reputation. Turning the ring removes just this loss.
def cash (visible : Bool) (gain loss : Nat) (take : Bool) : Int :=
  if take then (gain : Int) - (if visible then (loss : Int) else 0) else 0

def Best {A : Type} (better : A → A → Prop) (x : A) : Prop :=
  ∀ y, ¬ better y x

def lucrative (visible : Bool) (gain loss : Nat) (y x : Bool) : Prop :=
  cash visible gain loss x < cash visible gain loss y

theorem outward (visible : Bool) (gain loss : Nat) (take : Bool) :
    Best (lucrative visible gain loss) take ↔
      if take then (if visible then loss else 0) ≤ gain
      else gain ≤ (if visible then loss else 0) := by
  cases visible <;> cases take <;>
    simp [Best, lucrative, cash, Bool.forall_bool] <;> omega

-- Visible behavior can differ, yet both choose to take under impunity
-- if each maximizes only the external return.
theorem two_rings {g h l k : Nat} (pos : 0 < g) (del : g < l) (eager : k < h)
    (a b : Bool) :
    (Best (lucrative true g l) a ∧ Best (lucrative true h k) b ↔
       a = false ∧ b = true) ∧
    (Best (lucrative false g l) a ∧ Best (lucrative false h k) b ↔
       a = true ∧ b = true) := by
  cases a <;> cases b <;> simp only [outward] <;> simp <;> omega

-- A stylized internal contest, independently of detection. Spirit can
-- support rational judgment or oppose it. Appetite here means unruly
-- appetite alone. A test is a further temptation of strength t.
structure Soul where
  reason : Nat
  ally : Nat
  rival : Nat
  wild : Nat

def Governs (s : Soul) (t : Nat) : Prop :=
  s.wild + s.rival + t < s.reason + s.ally

def reserve (s : Soul) := s.reason + s.ally - (s.wild + s.rival)

theorem test_iff (s : Soul) (t : Nat) :
    Governs s t ↔ t < reserve s := by
  unfold Governs reserve
  omega

-- No moral label enters the dynamics. An episode can feed an unruly
-- desire or divert some spirit to its side. Either quantity can be zero.
structure Episode where
  feed : Nat
  turn : Nat

def step (s : Soul) (e : Episode) : Soul :=
  ⟨s.reason, s.ally - e.turn, s.rival + min s.ally e.turn, s.wild + e.feed⟩

def after : Soul → List Episode → Soul
  | s, [] => s
  | s, e :: t => after (step s e) t

def load (s : Soul) (p : List Episode) :=
  (p.map Episode.feed).sum + 2 * min s.ally (p.map Episode.turn).sum

theorem spirit_conserved (s : Soul) (p : List Episode) :
    (after s p).ally + (after s p).rival = s.ally + s.rival := by
  induction p generalizing s with
  | nil => rfl
  | cons e t ih => rw [after, ih]; simp only [step]; omega

-- Exact cumulative result, even after all available spirit has turned.
theorem remaining (s : Soul) (p : List Episode) :
    reserve (after s p) = reserve s - load s p := by
  induction p generalizing s with
  | nil => simp [load,after]
  | cons e t ih =>
    rw [after, ih]
    simp only [step,load,reserve,List.map_cons,List.sum_cons]
    omega

theorem test_after (s : Soul) (p : List Episode) (t : Nat) :
    Governs (after s p) t ↔ Governs s (t + load s p) := by
  rw [test_iff, remaining, test_iff]
  omega

theorem lost_test (s : Soul) (p : List Episode) :
    (∃ t, Governs s t ∧ ¬ Governs (after s p) t) ↔
       Governs s 0 ∧ 0 < load s p := by
  simp only [test_iff,remaining]
  constructor
  · rintro ⟨t,h,g⟩; omega
  intro h
  exact ⟨reserve s - 1, by omega, by omega⟩

theorem habituation (s : Soul) (p : List Episode)
    (each : ∀ e ∈ p, 0 < e.feed) (long : reserve s ≤ p.length) :
    ¬ Governs (after s p) 0 := by
  have bound : p.length ≤ (p.map Episode.feed).sum := by
    clear long
    induction p with
    | nil => simp
    | cons e t ih =>
      have a := each e (by simp)
      have b := ih (fun d h => each d (by simp [h]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [test_iff, remaining]
  unfold load
  omega

variable {A : Type}

-- Fortune includes public standing and can favor the unjust life.
-- This order gives priority to the ability to resist further pressures.
def prefers (s : Soul) (course : A → List Episode) (fortune : A → Nat) (x y : A) : Prop :=
  reserve (after s (course y)) < reserve (after s (course x)) ∨
    (reserve (after s (course y)) = reserve (after s (course x)) ∧ fortune y < fortune x)

theorem more_tests (s : Soul) (course : A → List Episode) (x y : A) :
    (∀ fortune, prefers s course fortune x y) ↔
      ∃ t, Governs (after s (course x)) t ∧ ¬ Governs (after s (course y)) t := by
  simp only [test_iff]
  constructor
  · intro h
    have gt := h (fun _ => 0)
    simp [prefers] at gt
    exact ⟨reserve (after s (course y)), gt, by omega⟩
  rintro ⟨t,h,g⟩ fortune
  exact .inl (by omega)

-- Practical justice is supplied independently of the psychological model.
-- A cost-free course is available. Characterize exactly when no arbitrary
-- distribution of public honors and wealth can make an unjust course best.
theorem reply_iff (s : Soul) (course : A → List Episode) (just : A → Prop)
    (safe : ∃ x, load s (course x) = 0) :
    (∀ fortune x, Best (prefers s course fortune) x → just x) ↔
    (∀ x, ¬ just x → Governs s 0 ∧ 0 < load s (course x)) := by
  constructor
  · intro always x wrong
    apply Classical.byContradiction
    intro fails
    rw [test_iff] at fails
    have same : reserve (after s (course x)) = reserve s := by
      rw [remaining]
      omega
    apply wrong
    apply always (fun _ => 0)
    intro y h
    simp only [prefers,same,remaining] at h
    omega
  rintro damage fortune x best
  apply Classical.byContradiction
  intro wrong
  obtain ⟨y,hy⟩ := safe
  obtain ⟨alive,hurt⟩ := damage x wrong
  rw [test_iff] at alive
  apply best y
  apply Or.inl
  rw [remaining,remaining,hy]
  omega

-- The numerical comparison is a rival account of advantage. Even if
-- damage is real, any fixed price for it can be outweighed.
def worth (s : Soul) (p : List Episode) (price goods : Nat) :=
  price * reserve (after s p) + goods

theorem price_boundary (s : Soul) (p : List Episode) (price goods : Nat) :
    worth s [] price 0 < worth s p price goods ↔
      price * min (reserve s) (load s p) < goods := by
  have h : reserve s = reserve (after s p) + min (reserve s) (load s p) := by
    rw [remaining]
    omega
  unfold worth
  rw [after, Nat.add_zero, h, Nat.mul_add]
  rw [← h, Nat.add_lt_add_iff_left]

theorem outbid (s : Soul) (p : List Episode) (price : Nat) :
    ∃ goods, worth s [] price 0 < worth s p price goods :=
  ⟨_, (price_boundary s p price _).mpr (Nat.lt_succ_self _)⟩

def keeper : Soul := ⟨6,2,0,3⟩
def raid : Episode := ⟨1,1⟩
def takeOnce (take : Bool) : List Episode := if take then [raid] else []
def prize (take : Bool) : Nat := if take then 8 else 0

-- The first theft still leaves the person able to resist a mild test.
-- Looking only for present breakdown misses the loss of future control.
def intact (take : Bool) : Prop := Governs (after keeper (takeOnce take)) 0

theorem storehouse :
    reserve keeper = 5 ∧ reserve (after keeper [raid]) = 2 ∧
    ¬ Governs (after keeper [raid,raid]) 0 ∧
    (∀ fortune, prefers keeper takeOnce fortune false true) ∧
    (∀ take, intact take) ∧
    worth keeper [] 2 0 < worth keeper [raid] 2 8 ∧
    worth keeper [raid] 3 8 < worth keeper [] 3 0 := by
  have h : ∀ fortune, prefers keeper takeOnce fortune false true := fun _ =>
    .inl (by decide)
  refine ⟨by decide,by decide,?_,h,?_,by decide,by decide⟩
  · unfold Governs
    decide
  intro take
  cases take <;> unfold intact Governs <;> decide

-- If the same outward taking has no effect on the internal contest,
-- even the priority order permits and favors it given the prize.
def neutral (take : Bool) : List Episode := if take then [⟨0,0⟩] else []

theorem missing_link :
    Best (prefers keeper neutral prize) true ∧ ¬ Best (prefers keeper neutral prize) false := by
  simp [Best, prefers, neutral, prize, Bool.forall_bool, reserve, after, step, keeper]

end Reconstruction

end Philosophy.Arguments.RingOfGyges
end
