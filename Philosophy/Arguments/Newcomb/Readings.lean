module

public import Philosophy.Arguments.Newcomb.Reconstruction

/-!
# Newcomb and Nozick — One box or two?

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Newcomb

/-!
## Alternative premises

How much policy dependence reverses the fixed-deposit advantage of both boxes?
-/

namespace Alternatives
open Reconstruction
def weightFor (a : Act) : List Trial → Nat
  | [] => 0
  | u::us => (if filled u a && u.ifOne != u.ifBoth then u.weight else 0) + weightFor a us

theorem balance (m k : Nat) (us : List Trial) :
    doValue m k .one us + (k * (observe us).size + m * weightFor .both us) =
    doValue m k .both us + m * weightFor .one us := by
  induction us with
  | nil => simp [doValue,weightFor,observe,Table.size,Table.row]
  | cons u us ih =>
    rw [cons_size,doValue,doValue,weightFor,weightFor]
    rcases u with ⟨a,x,y,n⟩
    cases x <;> cases y <;> simp [earn,filled,Nat.mul_add,Nat.add_mul,Nat.mul_comm n] <;> omega

theorem threshold (m k : Nat) (us : List Trial) :
    doValue m k .both us < doValue m k .one us ↔
    k * (observe us).size + m * weightFor .both us < m * weightFor .one us := by
  have h := balance m k us
  omega

def policy (r : Nat) : List Trial :=
  [⟨.one,true,false,r⟩,⟨.one,true,true,500-r⟩,⟨.both,false,false,500⟩]

theorem boundary :
    observe (policy 1) = observe (policy 2) ∧
    doValue 1000000 1000 .both (policy 1) = doValue 1000000 1000 .one (policy 1) ∧
    doValue 1000000 1000 .both (policy 2) < doValue 1000000 1000 .one (policy 2) ∧
    doValue 1000000 1000 .one (policy 0) < doValue 1000000 1000 .both (policy 0) ∧
    observe (policy 0) = observe (policy 1) := by decide
end Alternatives

/-!
## Boundary case

How much do successful forecasts after a change of choice tell us about the two boxes?
-/

namespace Boundary
open Reconstruction
def switch (u : Trial) : Trial :=
  {u with usual := match u.usual with | .one => .both | .both => .one}
def hits (us : List Trial) := (observe (us.map switch)).correct
def errors (us : List Trial) := (observe us).b + (observe us).c

theorem paired (us : List Trial) (m k : Nat) :
    doValue m k .one us + m * errors us + k * (observe us).size =
    doValue m k .both us + m * hits us := by
  induction us with
  | nil => simp [observe, doValue, errors, hits, Table.size, Table.row, Table.correct]
  | cons u us ih =>
    rw [cons_size]
    obtain ⟨act,one,both,w⟩ := u
    cases act <;> cases one <;> cases both <;>
      simp only [hits,errors,List.map_cons,observe,doValue,join,Table.correct,record,
        switch,filled,earn,ite_true,reduceCtorEq,ite_false] at * <;> grind

theorem identify (us : List Trial) (m k : Nat) :
    doValue m k .both us < doValue m k .one us ↔
      m * errors us + k * (observe us).size < m * hits us := by
  have h := paired us m k
  omega

theorem late (us : List Trial) (fixed : Fixed us) : hits us = errors us := by
  have h := paired us 1 0
  rw [causal_premium 1 0 us fixed] at h
  omega

theorem first_probe (us : List Trial) (perfect : errors us = 0)
    (size : (observe us).size = 2) :
    doValue 1000000 1000 .both us < doValue 1000000 1000 .one us ↔ 0 < hits us := by
  rw [identify,perfect,size]
  omega

def forecast (act : Act) (err : Bool) : Bool :=
  (match act with | .one => true | .both => false) ^^ err

def examine (track : Bool) (usual : Act) (err : Bool) (n : Nat) : Trial :=
  let predict := fun x => forecast (if track then x else usual) err
  ⟨usual,predict .one,predict .both,n⟩

def run (track : Bool) (t : Table) : List Trial :=
  [examine track .one false t.a, examine track .one true t.b,
   examine track .both true t.c, examine track .both false t.d]

theorem same_record (t : Table) (track : Bool) : observe (run track t) = t := by
  cases track <;> simp [run,examine,forecast,observe,join,record,filled]

theorem stable (t : Table) : run false t = sealed t := by rfl

theorem tracking (t : Table) (m k : Nat) :
    doValue m k .both (run true t) < doValue m k .one (run true t) ↔
    m * (t.b + t.c) + k * t.size < m * t.correct := by
  rw [identify, same_record]
  simp [errors, hits, Table.correct, run,examine,forecast,observe,join,record,filled,switch,Nat.add_comm]

def tilted : Table := ⟨1,0,90,10⟩

theorem lost_support :
    FavorsOne tilted 1000000 1000 ∧
    doValue 1000000 1000 .both (responsive tilted) < doValue 1000000 1000 .one (responsive tilted) ∧
    doValue 1000000 1000 .one (run true tilted) < doValue 1000000 1000 .both (run true tilted) := by
  unfold FavorsOne
  decide

theorem preserved_conflict :
    FavorsOne reliable 1000000 1000 ∧
    doValue 1000000 1000 .both (run true reliable) < doValue 1000000 1000 .one (run true reliable) ∧
    doValue 1000000 1000 .one (run false reliable) < doValue 1000000 1000 .both (run false reliable) := by
  unfold FavorsOne
  decide

def mixed (trackError : Bool) :=
  [examine false .one false 997, examine true .both false 2, examine trackError .both true 1]

theorem margin :
    observe (mixed true) = observe (mixed false) ∧
    FavorsOne (observe (mixed true)) 1000000 1000 ∧
    hits (mixed true) = 2 ∧ hits (mixed false) = 3 ∧
    doValue 1000000 1000 .both (mixed true) = doValue 1000000 1000 .one (mixed true) ∧
    doValue 1000000 1000 .both (mixed false) < doValue 1000000 1000 .one (mixed false) := by
  refine ⟨rfl,?_⟩
  unfold FavorsOne
  decide
def twins (track : Bool) :=
  [examine track .one false 1,examine track .one true 1,examine false .both false 1]

theorem hidden_response :
    observe (twins true) = observe (twins false) ∧
    observe ((twins true).map switch) = observe ((twins false).map switch) ∧
    FavorsOne (observe (twins true)) 1000000 1000 ∧ Fixed (twins false) ∧ ¬ Fixed (twins true) := by
  refine ⟨rfl,rfl,by unfold FavorsOne; decide,?_,?_⟩
  · intro u h
    simp [twins] at h
    rcases h with rfl | rfl | rfl <;> rfl
  intro h
  have no := h (examine true .one false 1) List.mem_cons_self
  contradiction

def hit (u : Trial) := forecast u.usual false == filled u u.usual

theorem identity_check (us : List Trial) :
    Fixed us ↔ ∀ u ∈ us, hit (switch u) = !hit u := by
  have indiv (u : Trial) : u.ifOne = u.ifBoth ↔ hit (switch u) = !hit u := by
    obtain ⟨act,o,b,w⟩ := u
    cases act <;> cases o <;> cases b <;> simp [forecast,switch,hit,filled]
  exact ⟨fun h u hu => (indiv u).mp (h u hu), fun h u hu => (indiv u).mpr (h u hu)⟩
end Boundary

/-!
## Related arguments

When does learning the basis of a prediction remove the conflict between conditioning and
dominance?
-/

namespace Exchange

open Reconstruction Act

-- T, the healthy father, is the full state. Academics take the bonus.
def utility : Act → Bool → Int
  | both, false => -20
  | one, false => -25
  | both, true => 100
  | one, true => 95

theorem careers (x : Act) (T : Bool) :
    utility x T + 25 = Int.ofNat (earn 120 5 x T) ∧
    utility one T < utility both T := by
  cases x <;> cases T <;> decide

def family : Table := ⟨9,1,1,9⟩

theorem unknown :
    9 * utility one true + utility one false = 10 * 83 ∧
    utility both true + 9 * utility both false = 10 * (-8) ∧
    FavorsOne family 120 5 ∧
    doValue 120 5 one (sealed family) < doValue 120 5 both (sealed family) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · unfold FavorsOne
    decide
  · exact causal_dominance _ _ _ (same_evidence family).2.1 (by decide) (by decide)

def Overlap (t : Table) := 0 < t.row one ∧ 0 < t.row both
def Screen (t : Table) := t.a * t.d = t.b * t.c

theorem both_iff (t : Table) (m k : Nat) :
    FavorsBoth t m k ↔
    m * (t.a*t.d) < m * (t.b*t.c) + k * (t.row one * t.row both) := by
  unfold FavorsBoth
  simp [conditioned,earn,Table.row]
  grind

theorem all_prizes (t : Table) (h : Overlap t) (k : Nat) (p : 0 < k) :
    (∀ m, FavorsBoth t m k) ↔ t.a*t.d ≤ t.b*t.c := by
  constructor
  · intro hb
    let m := k * (t.row one * t.row both)
    have b := (both_iff t m k).mp (hb m)
    apply Classical.byContradiction
    intro bad
    have ge := Nat.mul_le_mul_left m (show t.b*t.c + 1 ≤ t.a*t.d by omega)
    rw [Nat.mul_add, Nat.mul_one] at ge
    exact Nat.not_lt.mpr ge b
  · intro le m
    apply (both_iff t m k).mpr
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m le)
      (Nat.lt_add_of_pos_right (Nat.mul_pos p (Nat.mul_pos h.1 h.2)))

theorem screen_works (t : Table) (h : Overlap t) (s : Screen t)
    (m k : Nat) (p : 0 < k) : FavorsBoth t m k :=
  (all_prizes t h k p).mpr (Nat.le_of_eq s) m

def heardT := Table.mk 81 1 9 9
def heardS := Table.mk 9 9 1 81
def fatherT := Table.mk 90 0 10 0
def fatherS := Table.mk 0 10 0 90

theorem recording :
    join heardT heardS = join fatherT fatherS ∧
    join heardT heardS = symmetric 9 1 10 10 ∧
    heardT.a = 9 * heardS.a ∧ heardT.c = 9 * heardS.c ∧
    heardS.b = 9 * heardT.b ∧ heardS.d = 9 * heardT.d := by decide

theorem inspect (t : Table) (h : t = fatherT ∨ t = fatherS) :
    Overlap t ∧ Screen t ∧ FavorsBoth t 120 5 ∧ FavorsBoth t 1000 1 := by
  have fit : Overlap t ∧ Screen t := by
    rcases h with rfl | rfl <;> unfold Overlap Screen <;> decide
  exact ⟨fit.1,fit.2,screen_works _ fit.1 fit.2 120 5 (by decide),
    screen_works _ fit.1 fit.2 1000 1 (by decide)⟩

theorem noisy (t : Table) (h : t = heardT ∨ t = heardS) :
    Overlap t ∧ ¬ Screen t ∧ FavorsOne t 120 5 ∧ FavorsOne t 1000 1 := by
  rcases h with rfl | rfl <;> unfold Overlap Screen FavorsOne <;> decide

theorem stakes :
    let t := Table.mk 51 49 50 50
    Overlap t ∧ ¬ Screen t ∧ FavorsBoth t 120 5 ∧ FavorsOne t 1000 1 := by
  dsimp only
  unfold Overlap Screen FavorsBoth FavorsOne
  decide

theorem missing (m k : Nat) :
    let t := Table.mk 1 0 0 0
    Screen t ∧ ¬ Overlap t ∧ ¬ FavorsBoth t m k ∧ ¬ Tie t m k := by
  exact ⟨rfl, by unfold Overlap; decide, (no_unsupported_choice _ m k (Or.inr rfl)).2⟩

-- The two reports have the same marginal accuracy in two populations.
def marks (p q : Table) := Table.mk (p.a+p.c) (p.b+p.d) (q.a+q.c) (q.b+q.d)
def redundantT := Table.mk 1615 85 95 5
def redundantS := Table.mk 5 95 85 1615
def additionalT := Table.mk 1539 9 171 81
def additionalS := Table.mk 81 171 9 1539

theorem matched :
    join redundantT redundantS = symmetric 9 1 180 180 ∧
    join additionalT additionalS = join redundantT redundantS ∧
    marks redundantT redundantS = symmetric 19 1 90 90 ∧
    marks additionalT additionalS = marks redundantT redundantS := by decide

theorem usable (t : Table) (h : t = redundantT ∨ t = redundantS) :
    Overlap t ∧ Screen t ∧ FavorsBoth t 120 5 ∧ FavorsBoth t 1000 1 := by
  rcases h with rfl | rfl <;> unfold Overlap Screen FavorsBoth <;> decide

theorem residual (t : Table) (h : t = additionalT ∨ t = additionalS) :
    Overlap t ∧ ¬ Screen t ∧ FavorsOne t 120 5 ∧ FavorsOne t 1000 1 := by
  rcases h with rfl | rfl <;> unfold Overlap Screen FavorsOne <;> decide

theorem equal_strength (t s : Table) (m : t.a+t.c = 9*(t.b+t.d))
    (n : s.b+s.d = 9*(s.a+s.c))
    (pool : t.a+s.a = 9*(t.b+s.b))
    (u : Screen t) (v : Screen s) (a : Overlap t) : ¬ Overlap s := by
  intro b
  unfold Screen at u v
  have x : t.a = 9*t.b := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.add_pos_right (t.row one) a.2)
    simp [Table.row]
    grind
  have y : s.b = 9*s.a := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.add_pos_right (s.row one) b.2)
    simp [Table.row]
    grind
  simp [Overlap, Table.row] at b
  omega

theorem switch_test :
    let t := redundantT
    Screen t ∧ Overlap t ∧
    observe (sealed t) = observe (responsive t) ∧
    doValue 1000 1 one (sealed t) < doValue 1000 1 both (sealed t) ∧
    doValue 1000 1 both (responsive t) < doValue 1000 1 one (responsive t) := by
  dsimp only
  unfold Screen Overlap
  decide

-- Reading step 3 as a restriction on what can reach the examiner.
def PriorOnly {α : Type} (us : List Trial) (file : Trial → α) (predict : α → Bool) :=
  ∀ u ∈ us, ∀ x, filled u x = predict (file u)

theorem examiner {α : Type} (us : List Trial) (file : Trial → α) (predict : α → Bool)
    (seen : PriorOnly us file predict) (h : 0 < (observe us).size) :
    Fixed us ∧ doValue 1000 1 one us < doValue 1000 1 both us := by
  have same : Fixed us := fun u hu => (seen u hu one).trans (seen u hu both).symm
  exact ⟨same,causal_dominance _ _ _ same (by decide) h⟩

theorem unseen :
    let us := sealed (join additionalT additionalS)
    PriorOnly us Trial.ifOne id ∧
    FavorsOne (observe us) 1000 1 ∧ doValue 1000 1 one us < doValue 1000 1 both us := by
  intro us
  have h : PriorOnly us Trial.ifOne id := by
    intro u hu x
    cases x with
    | one => rfl
    | both => exact ((same_evidence _).2.1 u hu).symm
  refine ⟨h,?_,(examiner us _ _ h (by unfold us; decide)).2⟩
  unfold us FavorsOne
  decide

end Exchange

end Philosophy.Arguments.Newcomb
end
