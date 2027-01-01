module

public import Philosophy.Arguments.Utility.Reconstruction

/-!
# Mill — The proof of utility

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Utility

/-!
## Alternative premises

Does equal value for a unit given to any recipient require constant numerical gains across
populations?
-/

namespace Alternatives
open Reconstruction
def sameBase (f : Score) :=
  ∀ (p q r s : List Nat) (x y : Nat), p ++ x :: q = r ++ y :: s →
    f (p ++ (x+1) :: q) = f (r ++ (y+1) :: s)

theorem uniform (f : Score) (h : Transfer f) (a b : List Nat)
    (hl : a.length = b.length) (hs : a.sum = b.sum) : f a = f b := by
  cases a <;> cases b <;> simp at hl
  · rfl
  · rename_i x xs y ys
    simp only [List.sum_cons] at hs
    have u := collect f h [] x xs
    have v := collect f h [] y ys
    simp only [List.nil_append] at u v
    rw [u,v,hl,hs]

theorem within (f : Score) : sameBase f ↔ Transfer f := by
  constructor
  · intro h p q x y
    have k := h p (y :: q) (p ++ [x]) q x y (by simp)
    simpa using k
  · intro h p q r s x y e
    have l := congrArg List.length e
    have t := congrArg List.sum e
    apply uniform _ h
    · simpa using l
    · simp only [List.sum_append,List.sum_cons] at t ⊢
      omega

def square (x : List Nat) := x.sum * x.sum
theorem rescale :
    TotalOrder square ∧ sameBase square ∧
    square [1,0] - square [0,0] ≠ square [2,0] - square [1,0] := by
  have h : TotalOrder square := by
    intro x y _
    constructor
    · intro e
      apply Classical.byContradiction; intro l
      have k := Nat.lt_of_not_ge l
      exact Nat.not_le_of_gt (Nat.mul_self_lt_mul_self k) e
    · exact fun l => Nat.mul_le_mul l l
  exact ⟨h,(within _).mpr ((total_iff _).mp h).2,by decide⟩

theorem contrast :
    Gain priority ∧ ¬ sameBase priority ∧
    priority [2,0] - priority [1,0] < priority [1,1] - priority [1,0] :=
  ⟨priority_gain,fun h => rival.2.2.2.1 ((within _).mp h),by decide⟩
end Alternatives

/-!
## Boundary case

Can a fair lottery distinguish priority for the worse off from equal counting on a different
happiness scale?
-/

namespace Boundary
open Reconstruction

def swap (f : Score) :=
  ∀ (u v : List Nat) (x y : Nat), f (u ++ x::y::v) = f (u ++ y::x::v)

-- Twice the expected score when the chosen two people exchange places by lot.
def draw (f : Score) (u v : List Nat) (x y : Nat) :=
  f (u ++ x::y::v) + f (u ++ y::x::v)
def prospect (f : Score) :=
  ∀ u v x y, draw f u v (x+1) y = draw f u v x (y+1)

theorem recover (f : Score) (h : swap f) : prospect f ↔ Transfer f := by
  unfold prospect Transfer draw
  constructor
  · intro e u v x y
    have l := h u v (x+1) y
    have r := h u v x (y+1)
    have z := e u v x y
    omega
  · intro t u v x y
    rw [t u v x y, t u v y x]

theorem bridge {X : Type} (e : Ends X) (f : Score)
    (a : ∀ i, e.attainable i) (b : Personal e) (c : Evidence e)
    (d : CountsForAll e f) (h : swap f) :
    TotalOrder f ↔ prospect f := by
  rw [utility_bridge e f a b c d,recover f h]

theorem challenge : swap priority ∧ CountsForAll psychology priority ∧
    draw priority [] [] 2 0 = 6 ∧ draw priority [] [] 1 1 = 8 ∧
    ¬prospect priority ∧ prospect List.sum := by
  have h : swap priority := by
    intro u v x y
    exact priority_anonymous (List.Perm.append_left u (List.Perm.swap y x v))
  refine ⟨h,rival.1,by decide,by decide,fun z => rival.2.2.2.1 ((recover _ h).mp z),?_⟩
  intro u v x y
  simp only [draw,List.sum_append,List.sum_cons]
  omega

def weighted (xs : List Nat) := xs.sum + xs.headD 0

theorem mask : Gain weighted ∧ prospect weighted ∧ ¬Transfer weighted ∧ ¬swap weighted := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v x
    cases u <;> simp [weighted] <;> omega
  · intro u v x y
    cases u <;> simp [draw,weighted] <;> omega
  · intro h
    exact (by decide : weighted [1,0] ≠ weighted [0,1]) (h [] [] 0 0)
  · intro h
    exact (by decide : weighted [1,0] ≠ weighted [0,1]) (h [] [] 1 0)

def scale (n : Nat) := n + min n 1
def calibrated (f : Score) (xs : List Nat) := f (xs.map scale)
def fixed (a b x y : Nat) := a*x + b*y

theorem switched (a b : Nat) :
    (fixed a b 1 1 < fixed a b 0 2 ↔ a < b) ∧
    (fixed a b 2 0 < fixed a b 1 1 ↔ a < b) ∧
    (fixed a b 1 1 = fixed a b 0 2 ↔ a = b) ∧
    (fixed a b 2 0 = fixed a b 1 1 ↔ a = b) ∧
    priority [0,2] < priority [1,1] ∧ priority [2,0] < priority [1,1] := by
  simp [fixed,Nat.mul_two,priority]
  <;> omega

theorem disguise :
    (∀ x y, scale x < scale y ↔ x < y) ∧
    (∀ xs, calibrated List.sum xs = priority xs) ∧
    ¬prospect (calibrated List.sum) ∧ prospect List.sum := by
  refine ⟨?_,fun _ => rfl,challenge.2.2.2.2.1,challenge.2.2.2.2.2⟩
  intro x y
  unfold scale
  omega

-- Level reports [0,1] rise to [1,1] or [0,3]. Both gains are two calibrated units.
theorem calibrate :
    scale 1 - scale 0 = 2 ∧ scale 3 - scale 1 = 2 ∧
    calibrated List.sum [1,1] = calibrated List.sum [0,3] ∧
    calibrated priority [0,3] < calibrated priority [1,1] ∧
    draw (calibrated List.sum) [] [] 1 1 = draw (calibrated List.sum) [] [] 0 3 ∧
    draw (calibrated priority) [] [] 0 3 < draw (calibrated priority) [] [] 1 1 := by
  decide

def sumScale (h : Nat → Nat) (xs : List Nat) := (xs.map h).sum

theorem intervals (h : Nat → Nat) :
    prospect (sumScale h) ↔ ∀ n, h (n+1) + h 0 = h n + h 1 := by
  have sw : swap (sumScale h) := by
    intro u v x y
    simp [sumScale]
    omega
  rw [recover _ sw]
  constructor
  · intro t n
    simpa [sumScale] using t [] [] n 0
  · intro step u v x y
    have a := step x
    have b := step y
    simp [sumScale]
    omega

theorem plateau :
    priority [2,2] = priority [1,3] ∧
    calibrated priority [2,2] = calibrated priority [1,3] ∧
    calibrated List.sum [2,0] > calibrated List.sum [0,1] ∧
    calibrated List.sum [1,0] = calibrated List.sum [0,1] := by
  decide

end Boundary

/-!
## Related arguments

How much of the claim that every person desires something good must survive for total happiness
to govern social comparisons?
-/

namespace Exchange
open Reconstruction

variable {X : Type}
def atSize (n : Nat) (f : Score) :=
  ∀ xs ys, xs.length = n → ys.length = n → (f xs ≤ f ys ↔ xs.sum ≤ ys.sum)

def someGood (n : Nat) (e : Ends X) := ∃ i, i < n ∧ e.good i (e.happiness i)

theorem normalize (n : Nat) (f : Score) (tr : Transfer f) (xs ys : List Nat)
    (hx : xs.length = n) (hy : ys.length = n) (eq : xs.sum = ys.sum) : f xs = f ys := by
  cases xs with
  | nil => cases ys <;> first | rfl | simp only [List.length_cons,List.length_nil] at hx hy; omega
  | cons x xs =>
    cases ys with
    | nil => simp only [List.length_cons,List.length_nil] at hx hy; omega
    | cons y ys =>
      have a := collect f tr [] x xs
      have b := collect f tr [] y ys
      have len : xs.length = ys.length := by simp at hx hy; omega
      simp only [List.nil_append,len] at a b
      simp only [List.sum_cons] at eq
      rw [a,b,eq]

theorem one (n : Nat) (e : Ends X) (f : Score) (step : CountsForAll e f)
    (tr : Transfer f) (h : someGood n e) : atSize n f := by
  obtain ⟨i,l,g⟩ := h
  let pre := List.replicate i 0
  let post := List.replicate (n-(i+1)) 0
  let dist := fun a => pre ++ a :: post
  have len : ∀ a, (dist a).length = n := by intro; simp [dist,pre,post]; omega
  have sum : ∀ a, (dist a).sum = a := by intro; simp [dist,pre,post]
  have inc : ∀ a, f (dist a) < f (dist (a+1)) := by
    intro a
    apply step pre post a
    simpa [pre] using g
  intro xs ys x y
  rw [normalize n f tr xs (dist xs.sum) x (len _) (sum _).symm,
    normalize n f tr ys (dist ys.sum) y (len _) (sum _).symm]
  constructor
  · intro b
    exact Nat.le_of_not_lt (fun r => Nat.not_lt_of_le b
      (compare_chain (fun a => f (dist a)) inc _ _ r))
  · intro c
    rcases Nat.eq_or_lt_of_le c with eq|lt
    · rw [eq]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (compare_chain (fun a => f (dist a)) inc _ _ lt)

def skip (n : Nat) (xs : List Nat) := if xs.length = n then 0 else xs.sum

theorem boundary (n : Nat) (e : Ends X) (pos : 0 < n) :
    (∀ f, CountsForAll e f → Transfer f → atSize n f) ↔ someGood n e := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro h
    have count : CountsForAll e (skip n) := by
      intro pre post x g
      have lo : n ≤ pre.length := Nat.le_of_not_lt (fun lt => h ⟨_,lt,g⟩)
      have ne : pre.length + (post.length + 1) ≠ n := by omega
      simp [skip,ne]
    have tr : Transfer (skip n) := by
      intro pre post x y
      simp [skip]
      split <;> omega
    let rest := List.replicate (n-1) 0
    have eq : (1 :: rest).length = n := by simp [rest]; omega
    have b := (all _ count tr (1::rest) (0::rest) eq eq).mp
      (by simp only [skip,eq,show (0::rest).length = n from eq,↓reduceIte,Nat.le_refl])
    simp at b
    omega
  · exact fun g f c t => one n e f c t g

def hits (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => hits g k + if g k then 1 else 0

theorem positive (g : Nat → Bool) (n : Nat) :
    0 < hits g n ↔ ∃ i, i < n ∧ g i = true := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    constructor
    · intro h
      by_cases b : g n = true
      · exact ⟨n,Nat.lt_succ_self _,b⟩
      · simp [hits,b] at h
        obtain ⟨i,l,t⟩ := ih.mp h
        exact ⟨i,by omega,t⟩
    · rintro ⟨i,l,b⟩
      by_cases j : i = n
      · subst i
        simp [hits,b]
      · have h := ih.mpr ⟨i,by omega,b⟩
        simp only [hits]
        omega

def raises (n : Nat) (wanted other : Nat → Bool) :=
  hits other n < hits wanted n
def panel (g : Nat → Bool) : Ends Aim :=
  {psychology with good := fun i x => x = .happiness ∧ g i = true}

theorem survey (n : Nat) (g other : Nat → Bool) (r : raises n g other) (f : Score)
    (c : CountsForAll (panel g) f) (t : Transfer f) : atSize n f := by
  obtain ⟨i,l,b⟩ := (positive g n).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) r)
  exact one n _ _ c t ⟨i,l,rfl,b⟩

def last (i : Nat) := decide (i = 2)
def noneGood (_ : Nat) := false

theorem small :
    Personal (panel last) ∧ (∀ i, (panel last).attainable i) ∧
    raises 3 last noneGood ∧ ¬ Evidence (panel last) ∧
    ¬ (∀ f, CountsForAll (panel last) f → Transfer f → atSize 2 f) ∧
    (∀ f, CountsForAll (panel last) f → Transfer f → atSize 3 f) := by
  have r : raises 3 last noneGood := by unfold raises; decide
  refine ⟨virtue.1,fun _ => True.intro,r,?_,?_,survey _ _ _ r⟩
  · intro h
    have q : last 0 = true := (h 0 (.inl rfl)).2
    cases q
  · rw [boundary _ _ (by decide)]
    rintro ⟨i,l,_,b⟩
    simp [last] at b
    omega

theorem competing :
    CountsForAll (panel last) priority ∧ CountsForAll (panel last) List.sum ∧
    ¬ atSize 3 priority ∧ atSize 3 List.sum ∧
    ¬ raises 3 last last ∧ someGood 3 (panel last) := by
  refine ⟨fun a b x _ => priority_gain a b x,
    fun a b x _ => ((total_iff _).mp compatible.2.2).1 a b x,?_,
    fun _ _ _ _ => Iff.rfl,Nat.lt_irrefl _,⟨2,by decide,rfl,rfl⟩⟩
  intro h
  have hp := (h [4,0,0] [1,1,1] rfl rfl).mp (Nat.le_of_lt rival.2.1)
  exact (Nat.not_le_of_lt rival.2.2.1) hp

theorem transport (n : Nat) (g other target : Nat → Bool) (r : raises n g other)
    (valid : ∀ i, i < n → g i = true → ∃ j, j < n ∧ target j = true)
    (f : Score) (c : CountsForAll (panel target) f) (t : Transfer f) : atSize n f := by
  obtain ⟨i,l,b⟩ := (positive g n).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) r)
  obtain ⟨j,q,k⟩ := valid i l b
  exact one n _ _ c t ⟨j,q,rfl,k⟩

theorem separate :
    raises 3 last noneGood ∧
    (∃ f, CountsForAll (panel noneGood) f ∧ Transfer f ∧ ¬atSize 3 f) ∧
    (∃ f, CountsForAll (panel noneGood) f ∧ Transfer f ∧ atSize 3 f) := by
  refine ⟨small.2.2.1,?_,⟨List.sum,fun a b x _ =>
    ((total_iff _).mp compatible.2.2).1 a b x,compatible.2.1,fun _ _ _ _ => Iff.rfl⟩⟩
  apply Classical.byContradiction
  intro h
  have g := (boundary 3 (panel noneGood) (by decide)).mp
    (fun f c t => Classical.byContradiction (fun b => h ⟨f,c,t,b⟩))
  obtain ⟨_,_,_,b⟩ := g
  cases b

inductive End where | happiness | possession
open End

-- Sought and good both concern ends in themselves.
def money (intrinsic included : Bool) : Ends End where
  happiness _ := happiness
  attainable _ := True
  sought _ x := x = happiness ∨ intrinsic = true
  good _ x := x = happiness ∨ intrinsic = true
  part _ x := x = possession ∧ included = true

def pursues (e : Ends End) (canSpend : Bool) :=
  e.sought 0 possession ∨ canSpend = true

theorem object (i c : Bool) :
    pursues (money i c) true ∧
    (pursues (money i c) false ↔ i = true) ∧
    (SoleEnd (money i c) ↔ i = false ∨ c = true) := by
  refine ⟨.inr rfl,?_,?_⟩
  · simp [pursues,money]
  · constructor
    · intro h
      cases i
      · exact .inl rfl
      · exact .inr (h 0 possession (.inr rfl) |>.resolve_left (by intro e; cases e)).2
    · intro a
      apply constituents _ (fun _ _ g => g)
      rintro j x h
      cases i <;> cases x <;> simp_all [money]

theorem scope (i c : Bool) (f : Score) :
    (CountsForAll (money i c) f ↔ Gain f) ∧
    (CountsForAll (money i c) f → (TotalOrder f ↔ Transfer f)) := by
  exact ⟨⟨fun h a b n => h a b n (.inl rfl),fun h a b n _ => h a b n⟩,
    utility_bridge _ _ (fun _ => True.intro) (fun _ _ => .inl rfl) (fun _ h => h)⟩

theorem distinct :
    SoleEnd (money true true) ∧ ¬ SoleEnd (money true false) ∧
    (∀ c, CountsForAll (money true c) List.sum ∧
      CountsForAll (money true c) priority) ∧ TotalOrder List.sum ∧ ¬ TotalOrder priority := by
  refine ⟨(object true true).2.2.mpr (.inr rfl),fun h => ?_,fun c =>
    ⟨(scope true c _).1.mpr ((total_iff _).mp compatible.2.2).1,
    (scope true c _).1.mpr priority_gain⟩,compatible.2.2,rival.2.2.2.2⟩
  rcases (object true false).2.2.mp h with v | v <;> cases v
end Exchange

end Philosophy.Arguments.Utility
end
