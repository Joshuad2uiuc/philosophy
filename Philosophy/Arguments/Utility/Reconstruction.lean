module

public import Std

/-!
# Mill — The proof of utility

If every person’s happiness counts, must one unit of happiness have the same social value
whoever receives it?
-/

@[expose] public section
namespace Philosophy.Arguments.Utility

namespace Reconstruction

/-- Positions in any finite population are numbered from zero. "Sought" means
    desired as an end. A constituent can be sought in its own right. -/
structure Ends (X : Type) where
  happiness : Nat → X
  attainable : Nat → Prop
  sought : Nat → X → Prop
  good : Nat → X → Prop
  part : Nat → X → Prop

variable {X : Type}

def Personal (e : Ends X) : Prop :=
  ∀ i, e.attainable i → e.sought i (e.happiness i)

def Evidence (e : Ends X) : Prop :=
  ∀ i, e.sought i (e.happiness i) → e.good i (e.happiness i)

def Integrated (e : Ends X) : Prop :=
  ∀ i x, e.sought i x → x = e.happiness i ∨ e.part i x

def SoleEnd (e : Ends X) : Prop :=
  ∀ i x, e.good i x → x = e.happiness i ∨ e.part i x

theorem constituents (e : Ends X) (complete : ∀ i x, e.good i x → e.sought i x)
    (parts : Integrated e) : SoleEnd e :=
  fun i x h => parts i x (complete i x h)

abbrev Score := List Nat → Nat

/-- The step from a private good to a social reason, all other lives fixed. -/
def CountsForAll (e : Ends X) (f : Score) : Prop :=
  ∀ (pre post : List Nat) (x : Nat), e.good pre.length (e.happiness pre.length) →
    f (pre ++ x :: post) < f (pre ++ (x+1) :: post)

def Gain (f : Score) : Prop :=
  ∀ (pre post : List Nat) (x : Nat), f (pre ++ x :: post) < f (pre ++ (x+1) :: post)

theorem first_step (e : Ends X) (f : Score) (possible : ∀ i, e.attainable i)
    (personal : Personal e) (evidence : Evidence e) (social : CountsForAll e f) : Gain f :=
  fun pre post x => social pre post x (evidence _ (personal _ (possible _)))

/-- The stronger axiom makes a one-unit transfer between adjacent people neutral,
    even if they started at different levels. It goes beyond anonymity. -/
def Transfer (f : Score) : Prop :=
  ∀ (pre post : List Nat) (x y : Nat),
    f (pre ++ (x+1) :: y :: post) = f (pre ++ x :: (y+1) :: post)

def TotalOrder (f : Score) : Prop :=
  ∀ xs ys, xs.length = ys.length → (f xs ≤ f ys ↔ xs.sum ≤ ys.sum)

theorem move (f : Score) (h : Transfer f) (pre post : List Nat) (x y : Nat) :
    f (pre ++ x :: y :: post) = f (pre ++ (x+y) :: 0 :: post) := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    rw [← h pre post x y, ih (x+1)]
    rw [show x+1+y = x+y.succ by omega]

theorem collect (f : Score) (h : Transfer f) (pre : List Nat) (x : Nat) (xs : List Nat) :
    f (pre ++ x :: xs) =
      f (pre ++ (x+xs.sum) :: List.replicate xs.length 0) := by
  induction xs generalizing pre x with
  | nil => rfl
  | cons y ys ih =>
    have step := ih (pre ++ [x]) y
    simp only [List.append_assoc, List.cons_append, List.nil_append] at step
    rw [step, move f h]
    simp [List.replicate_succ]

theorem compare_chain (g : Nat → Nat) (inc : ∀ n, g n < g (n+1)) (a b : Nat)
    (lt : a < b) : g a < g b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst a; exact inc b
    · exact Nat.lt_trans (ih (by omega)) (inc b)

/-- Everyone in a nonempty finite population is better off. Contrast this
    with a trade between lives in which some improve and others lose. -/
inductive AllBetter : List Nat → List Nat → Prop
  | one {x y} : x < y → AllBetter [x] [y]
  | cons {x y xs ys} : x < y → AllBetter xs ys → AllBetter (x::xs) (y::ys)

theorem general_happiness (e : Ends X) (f : Score) (possible : ∀ i, e.attainable i)
    (personal : Personal e) (evidence : Evidence e) (social : CountsForAll e f)
    {xs ys : List Nat} (all : AllBetter xs ys) : f xs < f ys := by
  have gain := first_step e f possible personal evidence social
  have more (pre post : List Nat) (x y : Nat) (hlt : x < y) :
      f (pre ++ x::post) < f (pre ++ y::post) :=
    compare_chain (fun n => f (pre ++ n::post)) (gain pre post) x y hlt
  suffices h : ∀ pre, f (pre ++ xs) < f (pre ++ ys) from h []
  induction all with
  | one h => exact fun pre => more pre [] _ _ h
  | @cons x y xs ys h _ ih =>
    intro pre
    have tail := ih (pre ++ [y])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at tail
    exact Nat.lt_trans (more pre xs x y h) tail

theorem total_iff (f : Score) : TotalOrder f ↔ Gain f ∧ Transfer f := by
  constructor
  · intro h
    constructor
    · intro pre post x
      have ab := h (pre ++ x :: post) (pre ++ (x+1) :: post) (by simp)
      have ba := h (pre ++ (x+1) :: post) (pre ++ x :: post) (by simp)
      simp only [List.sum_append, List.sum_cons] at ab ba
      omega
    · intro pre post x y
      apply Nat.le_antisymm
      · rw [h _ _ (by simp)]
        simp only [List.sum_append, List.sum_cons]
        omega
      · rw [h _ _ (by simp)]
        simp only [List.sum_append, List.sum_cons]
        omega
  · rintro ⟨gain, shift⟩ xs ys size
    cases xs with
    | nil => cases ys <;> simp_all
    | cons x xs =>
      cases ys with
      | nil => simp at size
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at size
        have a := collect f shift [] x xs
        have b := collect f shift [] y ys
        simp only [List.nil_append, size] at a b
        rw [a,b]
        let g := fun n => f (n :: List.replicate ys.length 0)
        have inc : ∀ n, g n < g (n+1) := fun n => gain [] _ n
        change g (x+xs.sum) ≤ g (y+ys.sum) ↔ x+xs.sum ≤ y+ys.sum
        have strict := compare_chain g inc (x+xs.sum) (y+ys.sum)
        have reverse := compare_chain g inc (y+ys.sum) (x+xs.sum)
        by_cases eq : x+xs.sum = y+ys.sum
        · rw [eq]; simp
        · omega

theorem utility_bridge (e : Ends X) (f : Score) (possible : ∀ i, e.attainable i)
    (personal : Personal e) (evidence : Evidence e) (social : CountsForAll e f) :
    TotalOrder f ↔ Transfer f := by
  rw [total_iff]
  exact ⟨And.right, fun h => ⟨first_step e f possible personal evidence social, h⟩⟩

inductive Aim | happiness | virtue | fame
  deriving DecidableEq

def psychology : Ends Aim where
  happiness _ := .happiness
  attainable _ := True
  sought _ x := x = .happiness ∨ x = .virtue
  good _ x := x = .happiness ∨ x = .virtue
  part _ x := x = .virtue

theorem virtue :
    Personal psychology ∧ Evidence psychology ∧ SoleEnd psychology ∧
    psychology.sought 0 .virtue ∧ Aim.virtue ≠ psychology.happiness 0 := by
  exact ⟨fun _ _ => .inl rfl, fun _ h => h,
    constituents psychology (fun _ _ h => h) (fun _ _ h => h), .inr rfl, by decide⟩

theorem evidence_gap :
    ∃ e : Ends Aim, (∀ i, e.attainable i) ∧ Personal e ∧ Integrated e ∧ ¬ Evidence e := by
  refine ⟨{psychology with good := fun _ a => a = .virtue},
    fun _ => trivial, fun _ _ => .inl rfl, fun _ _ h => h, ?_⟩
  intro evidence
  exact (show Aim.happiness ≠ .virtue by decide) (evidence 0 (.inl rfl))

theorem aggregation_gap :
    Personal psychology ∧ Evidence psychology ∧ SoleEnd psychology ∧
    ∃ f : Score, AllBetter [1,1] [2,2] ∧ ¬ f [1,1] < f [2,2] ∧
      ¬ CountsForAll psychology f := by
  have both : AllBetter [1,1] [2,2] := .cons (by decide) (.one (by decide))
  let equalOnly := fun xs : List Nat => if xs.all (fun x => x == xs.headD 0) then 1 else 0
  have no : ¬ equalOnly [1,1] < equalOnly [2,2] := by decide +revert
  exact ⟨virtue.1, virtue.2.1, virtue.2.2.1, equalOnly, both, no, fun h =>
    no (general_happiness psychology equalOnly (fun _ => trivial) virtue.1 virtue.2.1 h both)⟩

/-- The first positive unit of each life counts double. -/
def priority (xs : List Nat) : Nat := (xs.map (fun x => x + min x 1)).sum

theorem priority_anonymous {xs ys : List Nat} (h : xs.Perm ys) : priority xs = priority ys :=
  by
    unfold priority
    induction h with
    | nil => rfl
    | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
    | swap x y xs =>
      simp only [List.map_cons, List.sum_cons]
      omega
    | trans _ _ left right => exact left.trans right

theorem priority_gain : Gain priority := by
  intro pre post n
  simp only [priority, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem rival :
    CountsForAll psychology priority ∧
    priority [4,0,0] < priority [1,1,1] ∧
    ([1,1,1] : List Nat).sum < ([4,0,0] : List Nat).sum ∧
    ¬ Transfer priority ∧ ¬ TotalOrder priority := by
  have fail : ¬ Transfer priority := fun h =>
    (show priority [2,0] ≠ priority [1,1] by decide) (h [] [] 1 0)
  exact ⟨fun pre post n _ => priority_gain pre post n, by decide, by decide, fail,
    fun h => fail ((total_iff _).mp h).2⟩

theorem compatible :
    CountsForAll psychology List.sum ∧ Transfer List.sum ∧ TotalOrder List.sum := by
  have total : TotalOrder List.sum := fun _ _ _ => Iff.rfl
  have both := (total_iff _).mp total
  exact ⟨fun pre post n _ => both.1 pre post n, both.2, total⟩

end Reconstruction

end Philosophy.Arguments.Utility
end
