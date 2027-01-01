module

public import Philosophy.Arguments.Cogito.Descartes

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace FiniteCues
open Cartesian
-- This is a proposed test for a mediated account, not a Cartesian premise.
-- The center is fixed. There is always one performer and one live token.
-- In the base world the center performs it. In world n someone else does,
-- with the discrepancy visible only at cue n.
abbrev sorts : Sorts := ⟨Option Nat,Unit,Unit,Bool⟩
def acts : Scene sorts where
  mode := fun _ _ _ => .conceive
  agent := fun w _ _ x => x = Option.isSome w
  bodily := fun _ _ _ => False

def here : Point sorts := ⟨none,(),(),false⟩
def other (n : Nat) : Point sorts := ⟨some n,(),(),false⟩

-- A change of center at a fixed world must also be handled. Use an explicit
-- observation of the center plus the observed sequence of cues for the act.
def stream (p : Point sorts) := (p.center,fun n : Nat => p.world = some n)

theorem full : Certifies acts Reflective stream := by
  intro p mine
  refine ⟨rfl, ?_⟩
  intro u hu
  change stream u = stream p at hu
  have c : u.center = p.center := congrArg Prod.fst hu
  have f : (fun n : Nat => u.world = some n) = (fun n : Nat => p.world = some n) :=
    congrArg Prod.snd hu
  have w : u.world = p.world := by
    cases hx : u.world with
    | some n => exact (Eq.mp (congrFun f n) hx).symm
    | none =>
      cases hy : p.world with
      | none => rfl
      | some n => exact False.elim ((by have hh := Eq.mpr (congrFun f n) hy; rw [hx] at hh; cases hh))
  apply (from_token_iff acts Reflective (by simp [Reflective]) u).mpr
  exact ⟨Or.inl rfl,c.trans (mine.2.trans (congrArg Option.isSome w.symm))⟩

def sample (indices : List Nat) (p : Point sorts) :=
  (p.center, indices.map (stream p).2)

end FiniteCues

namespace FiniteCues
open Cartesian

-- A local certificate for the base case consists of finitely many cue
-- answers after which every compatible candidate passes the token test.
def Confirms (indices : List Nat) (possible : State sorts) : Prop :=
  ∀ p, possible p → sample indices p = sample indices here → FromToken acts Reflective p

def within (n : Nat) : State sorts := fun p => ∀ i, p.world = some i → i < n

theorem bounded (n : Nat) : Confirms (List.range n) (within n) := by
  intro p hp eq
  apply (from_token_iff acts Reflective (by simp [Reflective]) p).mpr
  have c : p.center = false := congrArg Prod.fst eq
  have samples := congrArg Prod.snd eq
  change List.map (stream p).2 _ = List.map (stream here).2 _ at samples
  have w : p.world = none := by
    cases hx : p.world with
    | none => rfl
    | some i =>
      have e := List.map_inj_left.mp samples i (List.mem_range.mpr (hp i hx))
      have bad : (none : Option Nat) = some i := Eq.mp e hx
      cases bad
  exact ⟨Or.inl rfl,c.trans (congrArg Option.isSome w.symm)⟩

-- Even allowing a different finite certificate for each positive case
-- fails at this one base point. The failure persists for arbitrarily
-- late but finite stopping times on its all-negative answer sequence.
theorem no_finite_certificate (indices : List Nat) : ¬ Confirms indices (fun _ => True) := by
  intro h
  let i := indices.sum + 1
  have fresh : i ∉ indices := by
    have bound : ∀ (xs : List Nat) (n : Nat), n ∈ xs → n ≤ xs.sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro n hn
        rw [List.sum_cons]
        rcases List.mem_cons.mp hn with rfl | hm
        · omega
        · have := ih n hm
          omega
    intro hm
    have := bound indices _ hm
    omega
  have eq : sample indices (other i) = sample indices here := by
    refine Prod.ext rfl ?_
    apply List.map_congr_left
    intro j hj
    exact propext ⟨fun e => False.elim (fresh ((Option.some.inj e).symm ▸ hj)), fun e => nomatch e⟩
  exact Bool.false_ne_true (((from_token_iff acts Reflective (by simp [Reflective]) _).mp
    (h (other i) True.intro eq)).2)

theorem finite_fails (indices : List Nat) : ¬ Certifies acts Reflective (sample indices) := by
  intro cert
  apply no_finite_certificate indices
  exact fun p _ eq => (cert here ⟨Or.inl rfl,rfl⟩).2 p eq
end FiniteCues

end Philosophy.Arguments.Cogito
