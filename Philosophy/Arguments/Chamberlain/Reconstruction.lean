module

public import Std

/-!
# Nozick — Wilt Chamberlain

Does a fan’s right to spend a quarter imply a right to give away the last quarter in the
account?
-/

@[expose] public section
namespace Philosophy.Arguments.Chamberlain

namespace Reconstruction

abbrev Holdings := List Nat

def total : Holdings → Nat
  | [] => 0
  | h :: t => h + total t

-- Exactly one account is credited one unit. Slot order identifies people.
inductive Credit : Holdings → Holdings → Prop
  | here (x : Nat) (xs : Holdings) : Credit (x :: xs) ((x+1) :: xs)
  | later (x : Nat) {xs ys} : Credit xs ys → Credit (x :: xs) (x :: ys)

-- The common remainder is the ledger after debiting the giver and
-- before crediting the recipient. Distinct ledgers exclude self-payment.
def Move (x y : Holdings) := x ≠ y ∧ ∃ z, Credit z x ∧ Credit z y

inductive Route : Holdings → Holdings → Prop
  | stay (x : Holdings) : Route x x
  | next {x y z} : Move x y → Route y z → Route x z

variable {x y z : Holdings}

theorem credit_size (h : Credit x y) :
    x.length = y.length ∧ total y = total x + 1 := by
  induction h with
  | here => simp [total]; omega
  | later _ _ ih => simp only [List.length_cons, total]; omega

theorem credit_after (before : Holdings) (h : Credit x y) :
    Credit (before ++ x) (before ++ y) := by
  induction before with
  | nil => exact h
  | cons a _ ih => exact Credit.later a ih

theorem move_size (h : Move x y) : x.length = y.length ∧ total x = total y := by
  obtain ⟨_,z,hx,hy⟩ := h
  have := credit_size hx
  have := credit_size hy
  omega

theorem reverse_move (h : Move x y) : Move y x := by
  obtain ⟨ne,r,hx,hy⟩ := h
  exact ⟨Ne.symm ne,r,hy,hx⟩

theorem append_route (h : Route x y) (g : Route y z) : Route x z := by
  induction h with
  | stay => exact g
  | next m _ ih => exact .next m (ih g)

theorem reverse_route (h : Route x y) : Route y x := by
  induction h with
  | stay => exact .stay _
  | next m _ ih => exact append_route ih (.next (reverse_move m) (.stay _))

theorem route_size (h : Route x y) : x.length = y.length ∧ total x = total y := by
  induction h with
  | stay => exact ⟨rfl,rfl⟩
  | next m _ ih => have := move_size m; omega

theorem zero_total (h : total x = 0) : x = List.replicate x.length 0 := by
  induction x with
  | nil => rfl
  | cons a t ih =>
    rw [total] at h
    rw [List.length_cons, List.replicate_succ]
    exact List.cons.injEq .. |>.mpr ⟨by omega, ih (by omega)⟩

theorem take_one (h : 0 < total x) : ∃ z, Credit z x := by
  induction x with
  | nil => simp [total] at h
  | cons a t ih =>
    cases a with
    | zero =>
      obtain ⟨z,c⟩ := ih (by simpa [total] using h)
      exact ⟨_, .later 0 c⟩
    | succ a => exact ⟨_, .here a t⟩

-- Gather the entire ledger at the first account. This path witnesses
-- reachability, without predicting that anyone would consent to it.
theorem gather (n : Nat) (bank : Nat) (tail : Holdings) (h : total tail = n) :
    Route (bank :: tail) ((bank+n) :: List.replicate tail.length 0) := by
  induction n generalizing bank tail with
  | zero =>
    rw [Nat.add_zero, ← zero_total h]
    exact .stay _
  | succ n ih =>
    obtain ⟨rest,c⟩ := take_one (x := tail) (by omega)
    obtain ⟨size,amount⟩ := credit_size c
    have debit : Move (bank :: tail) ((bank+1) :: rest) :=
      ⟨by simp, bank :: rest, .later _ c, .here _ _⟩
    rw [← size, show bank + (n+1) = bank+1+n by omega]
    exact .next debit (ih (bank+1) rest (by omega))

theorem connected :
    Route x y ↔ x.length = y.length ∧ total x = total y := by
  refine ⟨route_size, ?_⟩
  rintro ⟨size,amount⟩
  cases x <;> cases y
  · exact .stay _
  · simp at size
  · simp at size
  case cons.cons a t b u =>
    have left := gather (total t) a t rfl
    have right := gather (total u) b u rfl
    simp only [List.length_cons, Nat.succ.injEq] at size
    rw [total, total] at amount
    rw [size,amount] at left
    exact append_route left (reverse_route right)

-- If a proposed end-state test treats all transfers between the
-- accounts as available, what restrictions can it impose?
def Preserved (J : Holdings → Prop) :=
  ∀ a b, J a → Move a b → J b

theorem along {J : Holdings → Prop} (free : Preserved J) (r : Route x y) (j : J x) : J y := by
  induction r with
  | stay => exact j
  | next m _ ih => exact ih (free _ _ j m)

theorem invariant_iff (J : Holdings → Prop) :
    Preserved J ↔ ∀ x y, x.length = y.length → total x = total y → (J x ↔ J y) := by
  constructor
  · intro free a b size amount
    have r : Route a b := connected.mpr ⟨size,amount⟩
    exact ⟨along free r, along free (reverse_route r)⟩
  intro h a b j m
  exact (h a b (move_size m).1 (move_size m).2).mp j

theorem crossing (J : Holdings → Prop) (size : x.length = y.length)
    (amount : total x = total y) (hx : J x) (hy : ¬ J y) :
    ∃ a b, J a ∧ Move a b ∧ ¬ J b := by
  apply Classical.byContradiction
  intro none
  have free : Preserved J := fun a b j m =>
    Classical.byContradiction fun n => none ⟨a,b,j,m,n⟩
  exact hy (((invariant_iff J).mp free _ _ size amount).mp hx)

-- Account zero is Chamberlain. The next k fans have paid, the rest
-- still have their full budgets. The monetary unit is a quarter.
def gate (base n k : Nat) : Holdings :=
  (base+1+k) :: (List.replicate k base ++ List.replicate (n-k) (base+1))

-- Rival. Only the surplus above a reserved share is disposable.
def Floor (r : Nat) (a : Holdings) := ∀ q, q ∈ a → r ≤ q

def Licensed (r : Nat) (a b : Holdings) :=
  a ≠ b ∧ ∃ c, Floor r c ∧ Credit c a ∧ Credit c b

theorem credit_safe {r : Nat} (c : Credit x y) (h : Floor r x) : Floor r y := by
  induction c with
  | here a t =>
    intro q hq
    rcases List.mem_cons.mp hq with eq | mem
    · have bound := h a (by simp)
      omega
    exact h q (List.mem_cons_of_mem _ mem)
  | later a _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with eq | mem
    · exact h q (by simp [eq])
    exact ih (fun v hv => h v (List.mem_cons_of_mem a hv)) q mem

theorem floor_both {r : Nat} (license : Licensed r x y) :
    Move x y ∧ Floor r x ∧ Floor r y := by
  obtain ⟨ne,c,h,hx,hy⟩ := license
  exact ⟨⟨ne,c,hx,hy⟩,credit_safe hx h,credit_safe hy h⟩

theorem ticket_above_floor (base n k : Nat) (hk : k < n) :
    Licensed base (gate base n k) (gate base n (k+1)) := by
  unfold gate
  rw [List.replicate_succ', List.append_assoc, List.singleton_append,
      show n-k = (n-(k+1))+1 by omega, List.replicate_succ]
  refine ⟨?_, _, ?_, .later (base+1+k) (credit_after (List.replicate k base) (.here base _)), ?_⟩
  · intro eq
    have := (List.cons.inj eq).1
    omega
  · intro q mem
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at mem
    omega
  rw [← Nat.add_assoc (base+1) k 1]
  exact .here _ _

theorem ticket (base n k : Nat) (hk : k < n) :
    Move (gate base n k) (gate base n (k+1)) :=
  (floor_both (ticket_above_floor base n k hk)).1

theorem season (base n k : Nat) (hk : k ≤ n) :
    Route (gate base n 0) (gate base n k) := by
  induction k with
  | zero => exact .stay _
  | succ k ih =>
    exact append_route (ih (by omega)) (.next (ticket base n k hk) (.stay _))

def EqualShares : Holdings → Prop
  | [] => True
  | a :: t => ∀ b, b ∈ t → b = a

theorem chamberlain (base n : Nat) (crowd : 0 < n) :
    EqualShares (gate base n 0) ∧ ¬ EqualShares (gate base n n) ∧
    total (gate base n 0) = total (gate base n n) ∧
    Route (gate base n 0) (gate base n n) := by
  have r := season base n n (Nat.le_refl _)
  refine ⟨?_,?_,(route_size r).2,r⟩
  · simp [gate, EqualShares, List.mem_replicate]
  intro eq
  have h : base = base+1+n := eq base (List.mem_append_left _ (List.mem_replicate.mpr
    ⟨Nat.ne_of_gt crowd, rfl⟩))
  omega

theorem season_justice (J : Holdings → Prop) (liberty : Preserved J) (base n : Nat)
    (start : J (gate base n 0)) : J (gate base n n) :=
  along liberty (season base n n (Nat.le_refl _)) start

theorem limited_liberty (r : Nat) (pos : 0 < r) :
    Licensed r [r+1,r+1] [r+2,r] ∧
    Floor r [r+1,r] ∧ Move [r+1,r] [r+2,r-1] ∧ ¬ Licensed r [r+1,r] [r+2,r-1] := by
  refine ⟨ticket_above_floor r 1 0 (by decide), by simp [Floor], ?_, ?_⟩
  · refine ⟨by simp, [r+1,r-1], .later _ ?_, .here _ _⟩
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using Credit.here (r-1) []
  intro h
  have bad := (floor_both h).2.2 (r-1) (by simp)
  omega

end Reconstruction

end Philosophy.Arguments.Chamberlain
end
