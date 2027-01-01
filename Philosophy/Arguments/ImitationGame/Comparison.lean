module

public import Philosophy.Arguments.ImitationGame.Reconstruction

/-!
# Turing — The imitation game

Does a record of judgments establish a correct identification rate at most 70% under the direct
two-player test?
-/

@[expose] public section
namespace Philosophy.Arguments.ImitationGame

namespace Comparison
inductive Mark where | H | M | U deriving DecidableEq
open Mark
structure Row where
  m : Mark
  h : Mark
  silent : Bool := false

def fits (a b : Mark) : Bool := decide (a = U ∨ a = b)
def can (r : Row) (b : Bool) : Bool :=
  if b then fits r.m M && fits r.h H else fits r.m H && fits r.h M
def explicitPair (r : Row) := if r.m = M ∧ r.h = H then 2 else 0
def coin (r : Row) := (can r true).toNat + (!can r false).toNat
def explicitMachine (r : Row) := if r.m = M then 2 else 0
def maximum (r : Row) := 2 * (can r true).toNat
abbrev Scoring := Row → Nat
def ok (rs : List Row) := rs.all fun r => can r true || can r false
def meets (f : Scoring) (rs : List Row) : Bool :=
  !rs.isEmpty && ok rs && decide (5 * (rs.map f).sum ≤ 7 * rs.length)

def book (a b : Nat) (x y : Mark) (s := false) :=
  List.replicate a ({m:=M,h:=H} : Row) ++ List.replicate b {m:=H,h:=M} ++
    List.replicate (10-a-b) {m:=x,h:=y,silent:=s}
def tests (f : Scoring) :=
  [book 7 3 U U, book 8 2 U U, book 6 2 U U, book 5 3 U U, book 7 0 U H,
   book 7 0 U M, book 7 0 U U true, book 7 0 H U, book 7 0 M U].map (meets f)
theorem both : tests explicitPair =
    [true,false,true,true,true,true,true,true,true] := by decide
theorem forced : tests coin =
    [true,false,true,true,false,true,false,true,false] := by decide
theorem published : tests explicitMachine =
    [true,false,true,true,true,true,true,true,false] := by decide

inductive Completion : List Row → Nat → Prop
| nil : Completion [] 0
| add {r rs b n} : can r b = true → Completion rs n →
    Completion (r :: rs) (b.toNat + n)

theorem upper {rs : List Row} {n : Nat} (h : Completion rs n) :
    2*n ≤ (rs.map maximum).sum := by
  induction h with
  | nil => simp
  | @add r rs b n hr _ ih =>
    simp only [List.map_cons, List.sum_cons, maximum]
    cases b
    · simp only [Bool.toNat_false]; omega
    · simp only [hr, Bool.toNat_true]; omega

theorem attain {rs : List Row} (h : ok rs = true) :
    ∃ n, Completion rs n ∧ 2*n = (rs.map maximum).sum := by
  induction rs with
  | nil => exact ⟨0,.nil,rfl⟩
  | cons r rs ih =>
    simp only [ok, List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨n,hn,e⟩ := ih h.2
    rcases h.1 with p|q
    · exact ⟨_,.add p hn,by simp [maximum,p,← e,Nat.mul_add]⟩
    · cases p : can r true
      · exact ⟨_,.add q hn,by simp [maximum,p,e]⟩
      · exact ⟨_,.add p hn,by simp [maximum,p,← e,Nat.mul_add]⟩

theorem robust {rs : List Row} (h : ok rs = true) (ne : rs ≠ []) :
    meets maximum rs = true ↔ ∀ n, Completion rs n → 10*n ≤ 7*rs.length := by
  simp [meets, h, ne]
  constructor
  · intro a n s; have := upper s; omega
  · intro a; obtain ⟨n,u,e⟩ := attain h; have := a n u; omega

theorem revised : tests maximum =
    [true,false,false,true,false,true,false,true,false] := by decide

theorem archive :
    let n := (Reconstruction.panel.map
      (Reconstruction.correct Reconstruction.talk (Reconstruction.batch false) (Reconstruction.batch true))).sum
    let rs := List.replicate n ({m:=M,h:=H} : Row) ++
              List.replicate (40-n) {m:=H,h:=M}
    [explicitPair,coin,explicitMachine,maximum].map (fun f => meets f rs)
      = [true,true,true,true] := by
  dsimp only
  rw [Reconstruction.average_can_hide_detection.1]
  decide

def raw (rs : List Row) : Bool :=
  !rs.isEmpty && decide (5*(rs.map explicitMachine).sum ≤ 7*rs.length)
theorem conflict :
    raw (book 7 0 H H) = true ∧ ok (book 7 0 H H) = false ∧
    ¬ ∃ n, Completion (book 7 0 H H) n := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨n,h⟩
  have all {rs : List Row} {k : Nat} (hh : Completion rs k) : ok rs = true := by
    induction hh with
    | nil => rfl
    | @add r rs b n hr _ ih =>
      cases b <;> simp [ok,hr] at ih ⊢ <;> exact ih
  have : ok (book 7 0 H H) = false := by decide
  exact Bool.noConfusion (this.symm.trans (all h))

-- X is the machine once, Y once. One fixed policy must give the same answer.
def pairCorrect (a b : Bool) := a.toNat + (!b).toNat
theorem tied (b : Bool) :
    10 * (6 + pairCorrect b b) = 7*10 ∧
    7*10 < 10 * (6 + pairCorrect true false) ∧
    meets maximum (book 6 2 U U) = false := by
  cases b <;> decide
theorem both_ways : Completion (book 6 2 U U) 8 ∧ Completion (book 6 2 U U) 6 := by
  constructor
  · exact .add (b:=true) rfl (.add (b:=true) rfl (.add (b:=true) rfl
      (.add (b:=true) rfl (.add (b:=true) rfl (.add (b:=true) rfl
      (.add (b:=false) rfl (.add (b:=false) rfl
      (.add (b:=true) rfl (.add (b:=true) rfl .nil)))))))))
  · exact .add (b:=true) rfl (.add (b:=true) rfl (.add (b:=true) rfl
      (.add (b:=true) rfl (.add (b:=true) rfl (.add (b:=true) rfl
      (.add (b:=false) rfl (.add (b:=false) rfl
      (.add (b:=false) rfl (.add (b:=false) rfl .nil)))))))))
end Comparison

end Philosophy.Arguments.ImitationGame
end
