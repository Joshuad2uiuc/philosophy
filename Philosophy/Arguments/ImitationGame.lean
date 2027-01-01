module

public import Philosophy.Arguments.ImitationGame.Readings
public import Philosophy.Arguments.ImitationGame.Comparison

/-!
# Turing — The imitation game

A pooled upper bound describes the uniformly chosen judge when recorded trial counts are equal.
With unequal counts, weight the trials within each judge’s sheet first.
-/

@[expose] public section
namespace Philosophy.Arguments.ImitationGame

namespace Revision
open Comparison

open Mark
def hits (xs : List Row) := (xs.map maximum).sum
def within (xs ys : List Row) (m n : Nat) :=
  5*(m*ys.length+n*xs.length) ≤ 7*xs.length*ys.length
def panel (xs ys : List Row) :=
  !xs.isEmpty && !ys.isEmpty && ok xs && ok ys &&
    decide (5*(hits xs*ys.length+hits ys*xs.length) ≤ 14*xs.length*ys.length)

theorem sharp {xs ys : List Row} (nx : xs ≠ []) (ny : ys ≠ [])
    (hx : ok xs = true) (hy : ok ys = true) :
    panel xs ys = true ↔ ∀ m n, Completion xs m → Completion ys n → within xs ys m n := by
  simp [panel,nx,ny,hx,hy]
  unfold within hits
  constructor
  · intro h m n a b
    have p := Nat.mul_le_mul_right ys.length (upper a)
    have q := Nat.mul_le_mul_right xs.length (upper b)
    simp only [Nat.mul_assoc] at h p q ⊢
    omega
  · intro h
    obtain ⟨m,cm,am⟩ := attain hx
    obtain ⟨n,cn,an⟩ := attain hy
    specialize h m n cm cn
    rw [← am,← an]
    simp only [Nat.mul_assoc] at h ⊢
    omega

theorem equal_length (xs ys : List Row) (e : xs.length = ys.length) :
    panel xs ys = meets maximum (xs ++ ys) := by
  by_cases b : ys.length = 0
  · have q : xs = [] := List.length_eq_zero_iff.mp (e.trans b)
    have r : ys = [] := List.length_eq_zero_iff.mp b
    simp [q,r,panel,meets]
  have nx : xs ≠ [] := fun h => b (by rw [← e,h];rfl)
  have ny : ys ≠ [] := fun h => b (by rw [h];rfl)
  apply Bool.eq_iff_iff.mpr
  simp [panel,meets,nx,ny,ok,hits,List.sum_append,e,← Nat.add_mul,
    ← Nat.mul_assoc,Nat.mul_le_mul_right_iff (show 0 < ys.length by omega)]
  omega

def jury (sheets : List (List Row)) (weights : List Nat) :=
  let z := sheets.zip weights
  !sheets.isEmpty && sheets.length == weights.length &&
    z.all (fun p => !p.1.isEmpty && ok p.1 && 0 < p.2) &&
    decide (5*(z.map (fun p => hits p.1 * p.2)).sum ≤
      7*(z.map (fun p => p.1.length * p.2)).sum)

theorem paired (xs ys : List Row) (a : xs ≠ []) (b : ys ≠ []) :
    jury [xs,ys] [ys.length,xs.length] = panel xs ys := by
  have nx : 0 < xs.length := List.length_pos_iff.mpr a
  have ny : 0 < ys.length := List.length_pos_iff.mpr b
  apply Bool.eq_iff_iff.mpr
  simp [jury,panel,nx,ny]
  rw [Nat.mul_comm ys.length xs.length]
  simp only [Nat.mul_assoc]
  grind

def single (xs : List Row) := jury (xs.map (fun x => [x])) (List.replicate xs.length 1)
theorem same_panel (xs : List Row) : single xs = meets maximum xs := by
  have ident : (xs.map (fun x => [x])).zip (List.replicate xs.length 1) =
      xs.map (fun x => ([x],1)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ,ih]
  have n (ys : List Row) : (ys.map (fun _ => 1 : Row → Nat)).sum = ys.length := by
    induction ys <;> simp_all [Nat.add_comm]
  simp [single,jury,ident,hits,meets,ok,Function.comp_def,n]

theorem original : tests (fun r => maximum r) =
    [true,false,false,true,false,true,false,true,false] := revised

def bad := List.replicate 2 (⟨H,M,false⟩ : Row)
def good := List.replicate 2 (⟨M,H,false⟩ : Row)
def high := book 7 2 U U
def low := book 5 4 U U

theorem pooled :
    meets maximum (high ++ bad) = true ∧ meets maximum (low ++ good) = true ∧
    meets coin (high ++ bad) = true ∧ meets coin (low ++ good) = true ∧
    hits (high ++ bad) = 16 ∧ hits (low ++ good) = 16 ∧
    ((high ++ bad).map coin).sum = 15 ∧ ((low ++ good).map coin).sum = 15 := by decide

theorem grouped :
    panel high bad = true ∧ panel low good = false ∧
    hits high = 16 ∧ hits bad = 0 ∧ hits low = 12 ∧ hits good = 4 ∧
    ok high = true ∧ ok bad = true ∧ ok low = true ∧ ok good = true := by decide

theorem counterexample :
    ∃ m n, Completion low m ∧ Completion good n ∧ ¬ within low good m n :=
  by
    obtain ⟨m,hm,em⟩ := attain (show ok low = true by decide)
    obtain ⟨n,hn,en⟩ := attain (show ok good = true by decide)
    change 2*m = 12 at em
    change 2*n = 4 at en
    exact ⟨m,n,hm,hn,by change ¬ 5*(m*2+n*10) ≤ 7*10*2; omega⟩

def many := book 6 4 U U
def fewer : List Row := [⟨M,H,false⟩,⟨U,U,false⟩]
def expected (xs ys : List Row) :=
  (xs.map coin).sum*ys.length+(ys.map coin).sum*xs.length

theorem unresolved :
    expected many fewer = 54 ∧ 4 * many.length * fewer.length = 80 ∧
    10 * expected many fewer ≤ 7 * (4 * many.length * fewer.length) ∧
    panel many fewer = false ∧ ok many = true ∧ ok fewer = true := by decide

theorem extremes :
    Completion many 6 ∧ Completion fewer 1 ∧ Completion fewer 2 ∧
    within many fewer 6 1 ∧ ¬ within many fewer 6 2 ∧
    6*fewer.length + 1*many.length = 22 ∧ 6*fewer.length + 2*many.length = 32 := by
  refine ⟨?_,.add (b:=true) rfl (.add (b:=false) rfl .nil),
    .add (b:=true) rfl (.add (b:=true) rfl .nil),?_⟩
  · obtain ⟨m,cm,hm⟩ := attain (show ok many = true by decide)
    change 2*m = 12 at hm
    rwa [show 6 = m by omega]
  · simp [within,many,fewer,book]

end Revision

end Philosophy.Arguments.ImitationGame
end
