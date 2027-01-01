module

public import Std

/-!
# Turing — The imitation game

Must a machine be hard to identify, or is it enough to fool the judge as often as a human
imitator does?
-/

@[expose] public section
namespace Philosophy.Arguments.ImitationGame

namespace Reconstruction

/- A state contains both respondents and the private seed. Questions
include the addressee. A leaf says whether X plays A. Equal multiplicity
lists represent a balanced, finite experiment. -/
abbrev Step (W Q : Type) := W → Q → Bool × W

inductive Judge (Q : Type) where
  | guess (xIsA : Bool)
  | ask (q : Q) (no yes : Judge Q)

variable {W V Q : Type}

def depth : Judge Q → Nat
  | .guess _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def branch (s : Step W Q) (q : Q) (b : Bool) : List W → List W
  | [] => []
  | w :: ws =>
    if (s w q).1 = b then (s w q).2 :: branch s q b ws else branch s q b ws

theorem partition (s : Step W Q) (q : Q) (xs : List W) :
    (branch s q false xs).length + (branch s q true xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    cases h : (s w q).1 <;> simp [branch, h] <;> omega

def countX (s : Step W Q) : Judge Q → List W → Nat
  | .guess b, xs => if b then xs.length else 0
  | .ask q l r, xs => countX s l (branch s q false xs) + countX s r (branch s q true xs)

def reverseVerdict : Judge Q → Judge Q
  | .guess b => .guess (!b)
  | .ask q l r => .ask q (reverseVerdict l) (reverseVerdict r)

theorem reverse_depth (t : Judge Q) : depth (reverseVerdict t) = depth t := by
  induction t with
  | guess => rfl
  | ask _ _ _ l r => simp [reverseVerdict, depth, l, r]

theorem complement (s : Step W Q) (t : Judge Q) (xs : List W) :
    countX s t xs + countX s (reverseVerdict t) xs = xs.length := by
  induction t generalizing xs with
  | guess b => cases b <;> simp [reverseVerdict, countX]
  | ask q _ _ l r =>
    have a := l (branch s q false xs)
    have b := r (branch s q true xs)
    have c := partition s q xs
    simp only [reverseVerdict, countX]
    omega

def correct (s : Step W Q) (xs ys : List W) (t : Judge Q) :=
  countX s t xs + countX s (reverseVerdict t) ys

-- Count states capable of producing each exact sequence of answers to
-- the questions on that path, including their order.
def traceCount (s : Step W Q) : List (Q × Bool) → List W → Nat
  | [], xs => xs.length
  | (q,b) :: rest, xs => traceCount s rest (branch s q b xs)

def agrees (s : Step W Q) (xs ys : List W) (n : Nat) :=
  ∀ u : List (Q × Bool), u.length ≤ n → traceCount s u xs = traceCount s u ys

def detector : List (Q × Bool) → Judge Q
  | [] => .guess true
  | (q,false) :: rest => .ask q (detector rest) (.guess false)
  | (q,true) :: rest => .ask q (.guess false) (detector rest)

theorem detects (s : Step W Q) (u : List (Q × Bool)) (xs : List W) :
    depth (detector u) = u.length ∧ countX s (detector u) xs = traceCount s u xs := by
  induction u generalizing xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons p us ih =>
    obtain ⟨q,b⟩ := p
    have h := ih (branch s q b xs)
    cases b <;> simp [detector, depth, countX, traceCount, h.1, h.2]

theorem same_tally (s : Step W Q) (xs ys : List W) (n : Nat)
    (h : agrees s xs ys n) (t : Judge Q) (limit : depth t ≤ n) :
    countX s t xs = countX s t ys := by
  induction t generalizing xs ys n with
  | guess b =>
    have eq : xs.length = ys.length := h [] (Nat.zero_le _)
    simp [countX, eq]
  | ask q t f l r =>
    have split (b : Bool) : agrees s (branch s q b xs) (branch s q b ys) (n-1) := by
      intro u hu
      have bound : ((q,b) :: u).length ≤ n := by simp only [depth] at limit; simp; omega
      exact h ((q,b) :: u) bound
    simp only [depth] at limit
    have a := l _ _ _ (split false) (by omega)
    have b := r _ _ _ (split true) (by omega)
    simp only [countX, a, b]

def noAdvantage (s : Step W Q) (xs ys : List W) (n : Nat) :=
  ∀ t, depth t ≤ n → correct s xs ys t ≤ xs.length

theorem interrogation_criterion (s : Step W Q) (xs ys : List W)
    (balanced : xs.length = ys.length) (n : Nat) :
    noAdvantage s xs ys n ↔ agrees s xs ys n := by
  constructor
  · intro h u hu
    obtain ⟨d, x⟩ := detects s u xs
    have y := (detects s u ys).2
    have a := h (detector u) (by omega)
    have b := h (reverseVerdict (detector u)) (by rw [reverse_depth]; omega)
    have c := complement s (detector u) xs
    have e := complement s (detector u) ys
    have f := complement s (reverseVerdict (detector u)) ys
    unfold correct at a b
    omega
  · intro h t d
    unfold correct
    rw [same_tally s xs ys n h t d, complement, balanced]
    exact Nat.le_refl _

/- A different implementation can preserve the score of every judge
in a baseline game even when both games are very easy to win. -/
def Simulates (s : Step W Q) (u : Step V Q) (read : W → V) :=
  ∀ w q, u (read w) q = ((s w q).1, read (s w q).2)

theorem simulation_branch {s : Step W Q} {u : Step V Q} {read : W → V}
    (h : Simulates s u read) (q : Q) (b : Bool) (xs : List W) :
    (branch s q b xs).map read = branch u q b (xs.map read) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, branch, h x q]
    split <;> simp [ih]

theorem simulation_tally {s : Step W Q} {u : Step V Q} {read : W → V}
    (h : Simulates s u read) (xs : List W) (t : Judge Q) :
    countX s t xs = countX u t (xs.map read) := by
  induction t generalizing xs with
  | guess => simp [countX]
  | ask q l r a b =>
    simp only [countX, a, b, simulation_branch h]

theorem baseline_parity {s : Step W Q} {u : Step V Q} {read : W → V}
    (h : Simulates s u read) (xs ys : List W) (t : Judge Q) :
    correct s xs ys t = correct u (xs.map read) (ys.map read) t := by
  simp only [correct, simulation_tally h]

-- The only question is "report the next bit", addressed to X or Y.
-- The first speaker type repeats, the other alternates.
structure Voice where
  alternating : Bool
  current : Bool

def advance (x : Voice) : Voice :=
  ⟨x.alternating, if x.alternating then !x.current else x.current⟩

abbrev Pair := Voice × Voice
def talk : Step Pair Bool
  | (x,y), true => (x.current, advance x, y)
  | (x,y), false => (y.current, x, advance y)

-- Reassociate the state explicitly when logging the number of turns.
def logged : Step (Pair × Nat) Bool :=
  fun w q => ((talk w.1 q).1, (talk w.1 q).2, w.2 + 1)

def batch (xAlt : Bool) : List Pair :=
  [false,true].flatMap fun b =>
    [false,true].map fun c => (⟨xAlt,b⟩, ⟨!xAlt,c⟩)

def startLog (xs : List Pair) := xs.map fun z => (z,(0 : Nat))

def repeatTest : Judge Bool :=
  .ask true (.ask true (.guess true) (.guess false)) (.ask true (.guess false) (.guess true))

theorem one_turn : noAdvantage talk (batch false) (batch true) 1 := by
  apply (interrogation_criterion talk (batch false) (batch true) rfl 1).mpr
  intro t ht
  match t with
  | [] => rfl
  | [(q,b)] => cases q <;> cases b <;> rfl
  | _ :: _ :: _ => simp at ht

theorem role_parity_yet_identifiable :
    (∀ t, correct logged (startLog (batch false)) (startLog (batch true)) t =
      correct talk (batch false) (batch true) t) ∧
    noAdvantage talk (batch false) (batch true) 1 ∧
    depth repeatTest = 2 ∧ correct talk (batch false) (batch true) repeatTest = 8 ∧
    ¬ noAdvantage talk (batch false) (batch true) 2 := by
  refine ⟨?_, one_turn, rfl, rfl, fun h => ?_⟩
  · intro t
    have h : Simulates logged talk Prod.fst := fun _ _ => rfl
    exact baseline_parity h (startLog (batch false)) (startLog (batch true)) t
  · have bad : (8 : Nat) ≤ 4 := h repeatTest (by decide)
    omega

-- Four constant judges and one perfect judge, weighted equally.
def panel : List (Judge Bool) :=
  [.guess true, .guess false, .guess true, .guess false, repeatTest]

theorem average_can_hide_detection :
    (panel.map (correct talk (batch false) (batch true))).sum = 24 ∧
    10 * (panel.map (correct talk (batch false) (batch true))).sum ≤ 7 * (panel.length * 8) ∧
    correct talk (batch false) (batch true) repeatTest = 8 := by
  exact ⟨rfl, by decide, rfl⟩

/- For each adaptive questioning policy, choose the majority assignment
   at each leaf. The sum of leafwise count discrepancies equals twice the
   gain available above the expected score of a fair coin flip. -/
def relabel (s : Step W Q) : Judge Q → List W → List W → Judge Q
  | .guess _, xs, ys => .guess (decide (ys.length ≤ xs.length))
  | .ask q l r, xs, ys =>
    .ask q (relabel s l (branch s q false xs) (branch s q false ys))
      (relabel s r (branch s q true xs) (branch s q true ys))

def margin (s : Step W Q) : Judge Q → List W → List W → Nat
  | .guess _, xs, ys => (xs.length - ys.length) + (ys.length - xs.length)
  | .ask q l r, xs, ys =>
    margin s l (branch s q false xs) (branch s q false ys) +
      margin s r (branch s q true xs) (branch s q true ys)

theorem score_split (s : Step W Q) (xs ys : List W) (q : Q) (l r : Judge Q) :
    correct s xs ys (.ask q l r) =
      correct s (branch s q false xs) (branch s q false ys) l +
      correct s (branch s q true xs) (branch s q true ys) r := by
  simp only [correct, countX, reverseVerdict]
  omega

theorem best_labels (s : Step W Q) (t : Judge Q) (xs ys : List W) :
    depth (relabel s t xs ys) = depth t ∧
    correct s xs ys t ≤ correct s xs ys (relabel s t xs ys) ∧
    2 * correct s xs ys (relabel s t xs ys) = xs.length + ys.length + margin s t xs ys := by
  induction t generalizing xs ys with
  | guess b =>
    by_cases h : ys.length ≤ xs.length <;> cases b <;>
      simp [relabel, depth, margin, correct, countX, reverseVerdict, h] <;> omega
  | ask q l r left right =>
    have a := left (branch s q false xs) (branch s q false ys)
    have b := right (branch s q true xs) (branch s q true ys)
    have x := partition s q xs
    have y := partition s q ys
    simp only [relabel, depth, margin, score_split, a.1, b.1]
    refine ⟨True.intro,Nat.add_le_add a.2.1 b.2.1,?_⟩
    rw [Nat.mul_add, a.2.2, b.2.2]
    omega

theorem score_ceiling (s : Step W Q) (xs ys : List W) (n cap : Nat) :
    (∀ t, depth t ≤ n → correct s xs ys t ≤ cap) ↔
      ∀ t, depth t ≤ n → xs.length + ys.length + margin s t xs ys ≤ 2 * cap := by
  constructor
  · intro h t ht
    have b := best_labels s t xs ys
    have limit := h (relabel s t xs ys) (by rw [b.1]; exact ht)
    omega
  · intro h t ht
    have b := best_labels s t xs ys
    have limit := h t ht
    omega

theorem repeat_margin :
    margin talk repeatTest (batch false) (batch true) = 8 ∧
    correct talk (batch false) (batch true) (relabel talk repeatTest (batch false) (batch true)) = 8 :=
  ⟨rfl,rfl⟩

end Reconstruction

end Philosophy.Arguments.ImitationGame
end
