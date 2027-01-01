module

public import Std

/-!
# Newcomb and Nozick — One box or two?

Does a predictor’s success tell me what I would gain by changing my choice of boxes?
-/

@[expose] public section
namespace Philosophy.Arguments.Newcomb

namespace Reconstruction

inductive Act where
  | one | both
deriving DecidableEq, Repr

-- Natural weights can encode arbitrary finite rational probabilities by
-- clearing denominators. Rows are acts, columns full and empty.
structure Table where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

def Table.row (t : Table) : Act → Nat
  | .one => t.a + t.b
  | .both => t.c + t.d

def Table.size (t : Table) := t.row .one + t.row .both
def Table.correct (t : Table) := t.a + t.d

def earn (prize bonus : Nat) (x : Act) (full : Bool) :=
  (if full then prize else 0) + (if x = .both then bonus else 0)

theorem dominance (prize bonus : Nat) (positive : 0 < bonus) (full : Bool) :
    earn prize bonus .one full < earn prize bonus .both full := by
  simp [earn,positive]

def conditioned (t : Table) (prize bonus : Nat) : Act → Nat
  | .one => t.a * earn prize bonus .one true + t.b * earn prize bonus .one false
  | .both => t.c * earn prize bonus .both true + t.d * earn prize bonus .both false

def FavorsOne (t : Table) (prize bonus : Nat) :=
  conditioned t prize bonus .both * t.row .one <
  conditioned t prize bonus .one * t.row .both

def FavorsBoth (t : Table) (prize bonus : Nat) :=
  conditioned t prize bonus .one * t.row .both <
  conditioned t prize bonus .both * t.row .one

def Tie (t : Table) (prize bonus : Nat) :=
  0 < t.row .one ∧ 0 < t.row .both ∧
  conditioned t prize bonus .one * t.row .both =
  conditioned t prize bonus .both * t.row .one

theorem no_unsupported_choice (t : Table) (m k : Nat)
    (h : t.row .one = 0 ∨ t.row .both = 0) :
    ¬ FavorsOne t m k ∧ ¬ FavorsBoth t m k ∧ ¬ Tie t m k := by
  simp [Table.row] at h
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp [FavorsOne,FavorsBoth,Tie,Table.row,conditioned,ha,hb]

-- Cancel the common full/full cell from the expected-utility inequality.
theorem evidential_iff (t : Table) (m k : Nat) :
    FavorsOne t m k ↔ m * (t.b*t.c) + k * (t.row .one * t.row .both) < m * (t.a*t.d) := by
  have lhs : conditioned t m k .both * t.row .one =
      m * (t.a*t.c) + (m * (t.b*t.c) + k * (t.row .one * t.row .both)) := by
    simp [conditioned,earn,Table.row]
    grind
  have rhs : conditioned t m k .one * t.row .both =
      m * (t.a*t.c) + m * (t.a*t.d) := by
    simp [conditioned,earn,Table.row]
    grind
  unfold FavorsOne
  rw [lhs,rhs]
  omega

-- Each row is a scaled copy of the same hit/miss experiment.
def symmetric (hit miss left right : Nat) : Table :=
  ⟨left*hit, left*miss, right*miss, right*hit⟩

theorem symmetric_iff (hit miss left right m k : Nat)
    (hl : 0 < left) (hr : 0 < right) (h : 0 < hit+miss) :
    FavorsOne (symmetric hit miss left right) m k ↔ m*miss + k*(hit+miss) < m*hit := by
  let t := symmetric hit miss left right
  let n := left * right * (hit+miss)
  let common := m * left * right * hit * miss
  have pos : 0 < n := Nat.mul_pos (Nat.mul_pos hl hr) h
  have first : m * (t.b*t.c) + k * (t.row .one * t.row .both) + common =
      n * (m*miss + k*(hit+miss)) := by
    simp [t,n,symmetric,Table.row,common]
    grind
  have second : m * (t.a*t.d) + common = n * (m*hit) := by
    simp [t,n,symmetric,common]
    grind
  change FavorsOne t m k ↔ _
  rw [evidential_iff]
  conv =>
    rhs
    rw [← Nat.mul_lt_mul_left pos, ← first, ← second]
  omega

-- Each type of agent has an ordinary action and a box state for each
-- intervention. Observations reveal only the state for the ordinary act.
structure Trial where
  usual : Act
  ifOne : Bool
  ifBoth : Bool
  weight : Nat

def filled (u : Trial) : Act → Bool
  | .one => u.ifOne
  | .both => u.ifBoth

def record (u : Trial) : Table :=
  match u.usual, filled u u.usual with
  | .one,true => ⟨u.weight,0,0,0⟩
  | .one,false => ⟨0,u.weight,0,0⟩
  | .both,true => ⟨0,0,u.weight,0⟩
  | .both,false => ⟨0,0,0,u.weight⟩

def join (s t : Table) : Table := ⟨s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d⟩

def observe : List Trial → Table
  | [] => ⟨0,0,0,0⟩
  | u::us => join (record u) (observe us)

def doValue (m k : Nat) (x : Act) : List Trial → Nat
  | [] => 0
  | u::us => u.weight * earn m k x (filled u x) + doValue m k x us

def Fixed (population : List Trial) :=
  ∀ u ∈ population, u.ifOne = u.ifBoth

theorem cons_size (u : Trial) (us : List Trial) :
    (observe (u::us)).size = u.weight + (observe us).size := by
  rcases u with ⟨a,x,y,n⟩
  cases a <;> cases x <;> cases y <;>
    simp [observe,join,record,filled,Table.size,Table.row] <;> omega

theorem causal_premium (m k : Nat) (us : List Trial) (fixed : Fixed us) :
    doValue m k .both us = doValue m k .one us + k * (observe us).size := by
  induction us with
  | nil => simp [observe,doValue,Table.size,Table.row]
  | cons u us ih =>
    have same := fixed u List.mem_cons_self
    have tail := ih (fun v hv => fixed v (List.mem_cons_of_mem _ hv))
    rw [cons_size, doValue,doValue,tail]
    simp [earn,filled,same]
    grind

theorem causal_dominance (m k : Nat) (us : List Trial) (fixed : Fixed us)
    (positive : 0 < k) (nonempty : 0 < (observe us).size) :
    doValue m k .one us < doValue m k .both us := by
  rw [causal_premium _ _ _ fixed]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos positive nonempty)

-- With only consistency between actual outcomes and potential outcomes,
-- the maximum number of extra full boxes under one-boxing is a + d.
theorem causal_upper_bound (m k : Nat) (us : List Trial) :
    doValue m k .one us + k * (observe us).size ≤
    doValue m k .both us + m * (observe us).correct := by
  induction us with
  | nil => simp [doValue,observe,Table.size,Table.row]
  | cons u us ih =>
    have step : u.weight * earn m k .one (filled u .one) + k * u.weight ≤
        u.weight * earn m k .both (filled u .both) + m * (record u).correct := by
      rcases u with ⟨a,x,y,n⟩
      cases a <;> cases x <;> cases y <;>
        simp [record,filled,earn,Table.correct,Nat.mul_add,Nat.mul_comm k n,Nat.mul_comm m n] <;>
        omega
    have count : (observe (u::us)).correct = (record u).correct + (observe us).correct := by
      simp [observe,join,Table.correct]
      omega
    rw [cons_size,count,doValue,doValue,Nat.mul_add k,Nat.mul_add m]
    omega

-- Two worlds with an identical distribution of observed evidence.
def sealed (t : Table) : List Trial :=
  [⟨.one,true,true,t.a⟩,⟨.one,false,false,t.b⟩,
   ⟨.both,true,true,t.c⟩,⟨.both,false,false,t.d⟩]

def responsive (t : Table) : List Trial :=
  [⟨.one,true,false,t.a⟩,⟨.one,false,false,t.b⟩,
   ⟨.both,true,true,t.c⟩,⟨.both,true,false,t.d⟩]

theorem same_evidence (t : Table) :
    observe (sealed t) = t ∧ Fixed (sealed t) ∧ observe (responsive t) = t := by
  constructor
  · simp [sealed,observe,join,record,filled]
  constructor
  · intro u h
    simp [sealed] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · simp [responsive,observe,join,record,filled]

theorem sharp_bound (t : Table) (m k : Nat) :
    doValue m k .one (responsive t) + k * t.size =
    doValue m k .both (responsive t) + m * t.correct := by
  simp [responsive,doValue,filled,earn,Table.size,Table.row,Table.correct]
  grind

theorem causal_one_possible_iff (t : Table) (m k : Nat) :
    (∃ us, observe us = t ∧ doValue m k .both us < doValue m k .one us) ↔
    k * t.size < m * t.correct := by
  constructor
  · rintro ⟨us,rfl,better⟩
    have bound := causal_upper_bound m k us
    omega
  · intro h
    refine ⟨responsive t,(same_evidence t).2.2,?_⟩
    have eq := sharp_bound t m k
    omega

-- A strict evidential recommendation implies that the same table admits
-- a causal completion supporting it. With a positive bonus it also admits
-- a completion yielding the opposite recommendation.
theorem observational_ambiguity (t : Table) (m k : Nat) (bonus : 0 < k)
    (ev : FavorsOne t m k) :
    (∃ us, observe us = t ∧ doValue m k .both us < doValue m k .one us) ∧
    (∃ us, observe us = t ∧ doValue m k .one us < doValue m k .both us) := by
  have pos : 0 < t.size := by
    apply Classical.byContradiction
    intro h
    exact (no_unsupported_choice t m k (Or.inl (by unfold Table.size at h; omega))).1 ev
  constructor
  · rw [causal_one_possible_iff]
    have inequality := Nat.mul_lt_mul_of_pos_right ((evidential_iff t m k).mp ev) pos
    have ident :
        m * (t.a*t.d) * t.size +
          m * (t.c * t.row .one * t.row .one + t.b * t.row .both * t.row .both) =
        m * t.correct * (t.row .one * t.row .both) + m * (t.b*t.c) * t.size := by
      simp only [Table.correct,Table.row,Table.size]
      grind
    rw [Nat.add_mul] at inequality
    have rearrange : k * (t.row .one * t.row .both) * t.size =
        k * t.size * (t.row .one * t.row .both) := by ac_rfl
    rw [rearrange] at inequality
    have scaled : k * t.size * (t.row .one * t.row .both) <
        m * t.correct * (t.row .one * t.row .both) := by omega
    exact Nat.lt_of_mul_lt_mul_right scaled
  · obtain ⟨same,fixed,_⟩ := same_evidence t
    exact ⟨sealed t,same,causal_dominance m k _ fixed bonus (by rw [same]; exact pos)⟩

def reliable : Table := ⟨99,1,1,99⟩
def constantGuess : Table := ⟨198,0,2,0⟩

theorem newcomb_conflict :
    let t := reliable
    let m := 1000000
    let k := 1000
    FavorsOne t m k ∧
    conditioned t m k .one = 990000 * t.row .one ∧
    conditioned t m k .both = 11000 * t.row .both ∧
    doValue m k .one (sealed t) = 500000 * t.size ∧
    doValue m k .both (sealed t) = 501000 * t.size ∧
    doValue m k .both (responsive t) < doValue m k .one (responsive t) := by
  simp only [FavorsOne]
  decide

theorem accuracy_insufficient :
    reliable.correct = constantGuess.correct ∧ reliable.size = constantGuess.size ∧
    FavorsOne reliable 1000000 1000 ∧ FavorsBoth constantGuess 1000000 1000 := by
  unfold FavorsOne FavorsBoth
  decide

theorem exact_tie : Tie ⟨1001,999,999,1001⟩ 1000000 1000 := by
  unfold Tie
  decide

end Reconstruction

end Philosophy.Arguments.Newcomb
end
