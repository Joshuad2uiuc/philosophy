module

public import Philosophy.Arguments.Wager.Reconstruction

/-!
# Pascal — The wager

May the player follow the specified plan all the way through?
-/

@[expose] public section
namespace Philosophy.Arguments.Wager

namespace Comparison
open Reconstruction
structure Path where
  decisions : List Nat
  wins : Bool
abbrev Plan := List Path
def take : Path := ⟨[],true⟩
def fail : Path := ⟨[],false⟩
def start (xs : Plan) := xs.any Path.wins
def safe (xs : Plan) := start xs && xs.all fun x =>
  x.decisions.all fun n => xs.any fun y => y.wins && decide (n ∈ y.decisions)
def coin : Plan := [⟨[1],true⟩,⟨[2],false⟩]
def locked : Plan := [take,fail]
def delay : Plan := [⟨[1],true⟩,fail]
def warning : Plan := [⟨[1,3],true⟩,⟨[2],false⟩]
def spontaneous : Plan := [⟨[1],true⟩,⟨[1],true⟩,⟨[2],false⟩,⟨[2],true⟩]
def tests (r : Plan → Bool) :=
  [[take],[fail],coin,locked,delay,warning,spontaneous,[fail]].map r
theorem adopted : tests start =
    [true,false,true,true,true,true,true,false] := by decide
theorem live : tests safe =
    [true,false,false,true,true,false,true,false] := by decide

def ratio (n m : Nat) (bound : n ≤ m) (pos : 0 < m) : Chance Rat := by
  have h : 0 < (m:Rat) := Rat.natCast_pos.mpr pos
  have g : (n:Rat) ≤ (m:Rat) := Rat.natCast_le_natCast.mpr bound
  have z := Rat.natCast_nonneg (a:=n)
  refine ⟨(n:Rat)/m,?_,?_⟩

  · have a := Rat.div_mul_cancel (a := (n:Rat)) (b:=(m:Rat)) (by grind)
    have b := Rat.mul_lt_mul_right (a := (n:Rat)/m) (b:=0) h
    grind
  · have a := Rat.div_mul_cancel (a := (n:Rat)) (b:=(m:Rat)) (by grind)
    have b := Rat.mul_lt_mul_right (b := (n:Rat)/m) (a:=1) h
    grind

def rate (xs : Plan) (h : 0 < xs.length) :=
  ratio (xs.filter Path.wins).length xs.length (List.length_filter_le _ _) h
theorem optimal (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val)
    (xs : Plan) (h : 0 < xs.length) :
    MaxEU fullMenu (score s p) (rate xs h) ↔ start xs = true := by
  rw [maximizing_iff s p hp fullMenu ⟨certain,trivial,by change (0:Rat)<1;decide⟩,
    and_iff_right (show fullMenu _ from trivial)]
  change 0 < (((xs.filter Path.wins).length:Rat)/xs.length) ↔ _
  rw [← Rat.mul_lt_mul_right (Rat.natCast_pos.mpr h),
      Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr h; grind),Rat.zero_mul,
      Rat.natCast_pos,List.length_pos_iff_exists_mem]
  simp [start]

def cell (xs : Plan) (n : Nat) := xs.filter fun x => decide (n ∈ x.decisions)
theorem conditional (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val)
    (xs : Plan) (h : 0 < xs.length) :
    safe xs = true ↔ MaxEU fullMenu (score s p) (rate xs h) ∧
      ∀ n, ∀ k : 0 < (cell xs n).length,
        MaxEU fullMenu (score s p) (rate (cell xs n) k) := by
  simp only [optimal s p hp,safe,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.length_pos_iff_exists_mem,cell,List.mem_filter,decide_eq_true_eq]
  unfold start
  simp only [List.any_eq_true,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨g,e⟩
    refine ⟨g,?_⟩
    rintro n ⟨x,hx,d⟩
    obtain ⟨y,u,v,w⟩ := e x hx n d
    exact ⟨y,⟨u,w⟩,v⟩
  · rintro ⟨g,e⟩
    refine ⟨g,?_⟩
    intro x hx n d
    obtain ⟨y,⟨u,w⟩,v⟩ := e n ⟨x,hx,d⟩
    exact ⟨y,u,v,w⟩

-- A final decision for each path would force every realized continuation to win.
def guaranteed (xs : Plan) := start xs && xs.all Path.wins
theorem no_risk : tests guaranteed =
    [true,false,false,false,false,false,false,false] := by decide

-- A record can also contain a reduced path whose lottery weight is zero.
abbrev Ledger := List (Path × Nat)
def expand (l : Ledger) : Plan := l.flatMap fun w => List.replicate w.2 w.1
def noisy (k : Nat) : Ledger :=
  [(⟨[1,3],true⟩,1),(⟨[2],false⟩,1),(⟨[2,3],true⟩,k)]
def rare (k : Nat) : Ledger := [(⟨[1,3],true⟩,1),(⟨[2],false⟩,k)]
theorem alarm (k : Nat) :
    (safe (expand (noisy k)) = true ↔ 0 < k) ∧
    (safe (expand (rare k)) = true ↔ k = 0) := by
  simp [safe,start,expand,noisy,rare]; grind

def decisive (xs : Plan) := ∀ x ∈ xs, x.wins = false → ∃ n ∈ x.decisions,
  ∀ y ∈ xs, n ∈ y.decisions → y.wins = false
theorem final_choice (xs : Plan) (h : decisive xs) :
    safe xs = guaranteed xs := by
  apply Bool.eq_iff_iff.mpr
  simp only [safe, guaranteed, Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨g,e⟩; refine ⟨g,?_⟩
    intro x hx
    cases b : x.wins with
    | true => rfl
    | false =>
      obtain ⟨n,d,z⟩ := h x hx b
      obtain ⟨y,u,v,w⟩ := e x hx n d
      exact (z y u w).symm.trans v
  · rintro ⟨g,e⟩
    exact ⟨g,fun x hx _ d => ⟨x,hx,e x hx,d⟩⟩

def mask (rename : Nat → Nat) (xs : Plan) :=
  xs.map fun x => {x with decisions:=x.decisions.map rename}
theorem concealment (rename : Nat → Nat) (xs : Plan) (old : safe xs = true) :
    safe (mask rename xs) = true := by
  simp [safe,mask,start,List.all_eq_true,List.any_eq_true] at *
  obtain ⟨root,k⟩ := old
  refine ⟨root,?_⟩; intro x hx n hn
  obtain ⟨y,hy,a,b⟩ := k x hx n hn
  exact ⟨y,hy,a,n,b,rfl⟩

theorem blind :
    safe coin = false ∧ safe (mask (fun _ => 0) coin) = true ∧
    start coin = start locked ∧ safe locked = true := by decide
end Comparison

end Philosophy.Arguments.Wager
end
