module

public import Philosophy.Arguments.Wager.Readings
public import Philosophy.Arguments.Wager.Comparison

/-!
# Pascal — The wager

At a live choice, rule out a continuation with no chance of the prize only when an available
alternative has positive support or a better finite return. Compare options executable on the
evidence.
-/

@[expose] public section
namespace Philosophy.Arguments.Wager

namespace Revision
open Comparison

open Reconstruction

structure Bid where
  possible : Bool
  finite : Rat

def value (a : Bid) : Value Rat :=
  if a.possible then .gain else .cash a.finite

theorem realizes (p q : Chance Rat) (positive : 0 < p.val) (k : Rat) :
    score ⟨k,k,k⟩ p q = value ⟨decide (0 < q.val),k⟩ := by
  by_cases h : 0 < q.val
  · simp [value,h]
    exact (standard_gain ..).mpr ⟨h,positive⟩
  · have e : q.val = 0 := by have := q.lower; grind
    simp [value,h]
    rw [score,finite_iff,finite_part]
    simp [standard,play,prior,bet,thenDraw,conventional,reaches,gains,losses,e,mix]
    grind

def best (a b : Bid) :=
  a.possible || (!b.possible && decide (b.finite ≤ a.finite))

theorem choose (a b : Bid) :
    best a b = true ↔ MaxEU (fun x => x = a ∨ x = b) value a := by
  have ok : atLeast (value a) (value a) := by
    simp [value]
    split <;> simp [atLeast]
  have test : best a b = true ↔ atLeast (value a) (value b) := by
    rcases a with ⟨_|_,x⟩ <;> rcases b with ⟨_|_,y⟩ <;> simp [best,value,atLeast]
  rw [test]
  constructor
  · intro h
    refine ⟨.inl rfl,?_⟩
    rintro _ (rfl|rfl) <;> assumption
  · exact fun h => h.2 b (.inr rfl)

-- A positive alternative remains available at entry. At each reached
-- information set compare continuing with one available intervention.
def follow (xs : Plan) (payoff : Nat → Rat) (alternative : Nat → Bid) :=
  start xs && xs.all fun x =>
    x.decisions.all fun n => best ⟨start (cell xs n),payoff n⟩ (alternative n)

theorem reachable (xs : Plan) (payoff : Nat → Rat) (alternative : Nat → Bid)
    (liveAt : ∀ n, (alternative n).possible = true) :
    follow xs payoff alternative = safe xs := by
  apply Bool.eq_iff_iff.mpr
  simp [follow,safe,best,liveAt,start,cell]
  grind

theorem returns (s : Stakes Rat) (p : Chance Rat) (hp : 0 < p.val) (xs : Plan)
    (ne : 0 < xs.length) (k : Nat → Rat) (b : Nat → Bid)
    (h : ∀ n, (b n).possible = true) :
    follow xs k b = true ↔ MaxEU fullMenu (score s p) (rate xs ne) ∧
      ∀ n, ∀ u : 0 < (cell xs n).length,
        MaxEU fullMenu (score s p) (rate (cell xs n) u) := by
  rw [reachable _ _ _ h,conditional s p hp]

-- Only the adverse draw reveals a live choice. No terminal choice on success.
def lapse : Plan := [Comparison.take,⟨[1],false⟩]
def routine (time needed : Nat) (effective : Bool) (cash : Rat) : Bid :=
  ⟨decide (needed ≤ time) && effective,cash⟩

theorem old_answers :
    start lapse = true ∧ safe lapse = false ∧ cell lapse 1 = [⟨[1],false⟩] := ⟨rfl,rfl,rfl⟩

theorem condition (time needed : Nat) (works : Bool) (stop study : Rat) :
    follow lapse (fun _ => stop) (fun _ => routine time needed works study) = true ↔
      (time < needed ∨ works = false) ∧ study ≤ stop := by
  simp [best,routine,follow,lapse,Comparison.take,start,cell]
  intro _; exact decide_eq_true_iff

theorem cases_of_time :
    follow lapse (fun _ => 1) (fun _ => routine 1 2 true 0) = true ∧
    follow lapse (fun _ => 1) (fun _ => routine 2 2 true 0) = false ∧
    follow lapse (fun _ => 1) (fun _ => routine 1 2 true 2) = false ∧
    follow lapse (fun _ => 1) (fun _ => routine 2 2 false 0) = true := by decide

theorem at_entry (p : Chance Rat) (positive : 0 < p.val) (s : Stakes Rat) :
    MaxEU fullMenu (score s p) (rate lapse (by decide)) :=
  (optimal _ _ positive _ _).mpr old_answers.1

theorem old_probes (k : Nat → Rat) (b : Nat → Bid) (h : ∀ n, (b n).possible = true) :
    tests (fun xs => follow xs k b) = [true,false,false,true,true,false,true,false] := by
  rw [show (fun xs => follow xs k b) = safe from funext (fun _ => reachable _ _ _ h)]
  exact live

theorem at_nodes (xs : Plan) (payoff : Nat → Rat) (alternative : Nat → Bid) :
    follow xs payoff alternative = true ↔ start xs = true ∧
      ∀ n, 0 < (cell xs n).length →
        let prescribed : Bid := ⟨start (cell xs n),payoff n⟩
        MaxEU (fun x => x = prescribed ∨ x = alternative n) value prescribed := by
  simp only [follow,Bool.and_eq_true,List.all_eq_true,← choose,List.length_pos_iff_exists_mem,cell,
    List.mem_filter,decide_eq_true_eq]
  grind

theorem variable_cash (s : Stakes Rat) (p q : Chance Rat) (positive : 0 < p.val) :
    score s p q = value ⟨decide (0 < q.val), mix p s.f₁ s.f₃⟩ := by
  by_cases h : 0 < q.val
  · simp [value,h]
    exact (standard_gain ..).mpr ⟨h,positive⟩
  · have e : q.val = 0 := by have := q.lower; grind
    simp [value,h]
    rw [score,finite_iff,finite_part]
    simp [standard,play,prior,bet,thenDraw,conventional,reaches,gains,losses,e,mix]
    grind

-- Positive paths are repeated according to their weights. At a warning,
-- the routine works on precisely those paths long enough for it to operate.
def enough (required : Nat) (d : Nat) := decide (required ≤ d)
def bid (ds : List Nat) (required : Nat) (cost : Rat) (study : Bool) : Bid :=
  if study then ⟨ds.any (enough required),-cost⟩ else ⟨false,0⟩
def canFollow (ds : List Nat) (required : Nat) (cost : Rat) (rule : Nat → Bool) :=
  ∃ b, (∀ d ∈ ds, rule d = b) ∧
    MaxEU (fun x => x = bid ds required cost b ∨ x = bid ds required cost (!b))
      value (bid ds required cost b)

theorem opt (ds : List Nat) (required : Nat) (cost : Rat) (expensive : 0 < cost)
    (b : Bool) :
    best (bid ds required cost b) (bid ds required cost (!b)) = true ↔
      b = ds.any (enough required) := by
  cases b <;> cases h : ds.any (enough required) <;> simp [best,bid,h] <;> grind

theorem implement (ds : List Nat) (required : Nat) (cost : Rat) (expensive : 0 < cost)
    (rule : Nat → Bool) :
    canFollow ds required cost rule ↔
      ∀ d ∈ ds, rule d = ds.any (enough required) := by
  constructor
  · rintro ⟨b,k,m⟩ d hd
    exact (k d hd).trans ((opt _ _ _ expensive b).mp ((choose ..).mpr m))
  · intro h
    exact ⟨_,h,(choose ..).mp ((opt _ _ _ expensive _).mpr rfl)⟩

theorem informed (d required : Nat) (cost : Rat) (expensive : 0 < cost) :
    canFollow [d] required cost (enough required) := by
  rw [implement _ _ _ expensive]
  simp

def shortMajority (n : Nat) := 2 :: List.replicate (n+1) 1

theorem pooling (n : Nat) (cost : Rat) (expensive : 0 < cost) :
    ¬ canFollow (shortMajority n) 2 cost (enough 2) ∧
    ¬ canFollow (shortMajority n) 2 cost (fun _ => false) ∧
    canFollow (shortMajority n) 2 cost (fun _ => true) ∧
    canFollow (List.replicate (n+1) 1) 2 cost (fun _ => false) := by
  have reachable : (shortMajority n).any (enough 2) = true := by
    simp [shortMajority,enough]
  have lost : (List.replicate (n+1) 1).any (enough 2) = false := by
    simp [enough]
  simp only [implement _ _ _ expensive,reachable,lost]
  simp [shortMajority,enough]
  exact ⟨1,fun _ => rfl⟩

def fullPlan (ds : List Nat) (rule : Nat → Bool) : Plan :=
  Comparison.take :: ds.map fun d => ⟨[1],rule d && enough 2 d⟩

theorem entrance (ds : List Nat) (rule : Nat → Bool) :
    start (fullPlan ds rule) = true := rfl

theorem chance (ds : List Nat) :
    start (cell (fullPlan ds (fun _ => true)) 1) = ds.any (enough 2) ∧
    start (cell (fullPlan ds (fun _ => false)) 1) = false := by
  apply And.intro
  · apply Bool.eq_iff_iff.mpr
    simp [start,cell,fullPlan,Comparison.take]
  · simp [start,cell,fullPlan,Comparison.take]

theorem remedies :
    canFollow [1] 2 1 (fun _ => false) ∧ ¬ canFollow [2] 2 1 (fun _ => false) := by
  simp [implement _ _ 1 (by decide),enough]

theorem unseen {ds : List Nat} {x y : Nat} (hx : x ∈ ds) (hy : y ∈ ds)
    (lo : x < 2) (hi : 2 ≤ y) :
    ¬ ∃ b, ∀ d ∈ ds, enough 2 d = b := by
  rintro ⟨b,rule⟩
  have same := (rule x hx).trans (rule y hy).symm
  simp [enough,hi,Nat.not_le.mpr lo] at same

end Revision

end Philosophy.Arguments.Wager
end
