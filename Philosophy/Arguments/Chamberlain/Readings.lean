module

public import Philosophy.Arguments.Chamberlain.Reconstruction

/-!
# Nozick — Wilt Chamberlain

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Chamberlain

/-!
## Alternative premises

Can a recipient ceiling preserve a nonconstant distributional rule?
-/

namespace Alternatives
open Reconstruction
variable {r c n i j : Nat}

-- At fixed total n, i determines the ledger [i,n-i].
def safe (r c n i : Nat) := i ≤ n ∧ r ≤ i ∧ i ≤ c ∧ r ≤ n-i ∧ n-i ≤ c

def permitted (both : Bool) (r c n i j : Nat) :=
  safe r c n i ∧ safe r c n j ∧ (j = i+1 ∨ (both = true ∧ i = j+1))

def preserved (both : Bool) (r c n : Nat) (J : Nat → Prop) :=
  ∀ i j, permitted both r c n i j → J i → J j

theorem underlying {b : Bool} (h : permitted b r c n i j) :
    Licensed r [i,n-i] [j,n-j] := by
  have up (x y : Nat) (a : safe r c n x) (d : safe r c n y) (succ : y = x+1) :
      Licensed r [x,n-x] [y,n-y] := by
    unfold safe at *
    refine ⟨by simp [succ], [x,n-y], by simp [Floor]; omega, ?_,?_⟩
    · exact .later _ (by
        have eq : n-x = n-y+1 := by omega
        rw [eq]
        exact .here _ _)
    · rw [succ]
      exact .here _ _
  rcases h with ⟨a,d,e|⟨_,e⟩⟩
  · exact up _ _ a d e
  · obtain ⟨ne,z,hz,x,y⟩ := up _ _ d a e
    exact ⟨Ne.symm ne,z,hz,y,x⟩

theorem transport {J : Nat → Prop} (p : preserved true r c n J)
    (a : safe r c n i) (d : safe r c n j) (le : i ≤ j) : J i ↔ J j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
    have h : safe r c n j := by unfold safe at *; omega
    exact (ih h (by omega)).trans ⟨p j (j+1) ⟨h,d,.inl rfl⟩,
      p (j+1) j ⟨d,h,.inr ⟨rfl,rfl⟩⟩⟩

theorem symmetry (J : Nat → Prop) :
    preserved true r c n J ↔ ∀ i j, safe r c n i → safe r c n j → (J i ↔ J j) := by
  constructor
  · intro p x y a b
    rcases Nat.le_total x y with h|h
    · exact transport p a b h
    · exact (transport p b a h).symm
  · exact fun k x y h => (k x y h.1 h.2.1).mp

theorem consent :
    permitted false 1 3 4 1 2 ∧ ¬ permitted false 1 3 4 2 1 ∧
    preserved false 1 3 4 (fun x => 2 ≤ x) ∧
    ¬ preserved true 1 3 4 (fun x => 2 ≤ x) := by
  refine ⟨by simp [permitted,safe],by simp [permitted,safe],?_,?_⟩
  · intro x y h h2
    simp [permitted] at h
    omega
  · intro p
    have h := p 2 1 (by simp [permitted,safe]) (by decide)
    omega

theorem ceiling_binds :
    Licensed 1 [3,2] [4,1] ∧ permitted true 1 4 5 3 4 ∧
    ¬ permitted true 1 3 5 3 4 ∧ permitted true 1 3 5 3 2 := by
  have h : permitted true 1 4 5 3 4 := by simp [permitted,safe]
  exact ⟨underlying h,h,by simp [permitted,safe],by simp [permitted,safe]⟩
end Alternatives

/-!
## Boundary case

If a spectator keeps every quarter, can ticket payments still cost that spectator an
opportunity?
-/

namespace Boundary
open Reconstruction

def ledger (r gap n k : Nat) : Holdings := (r+1+gap) :: gate r n k
def wallet (r : Nat) (l : Holdings) := l.headD 0 - r
def pot (r : Nat) (l : Holdings) := l.tail.headD 0 - r
def Buy (r price : Nat) (l : Holdings) := price ≤ wallet r l

theorem still_licensed (r gap n k : Nat) (less : k < n) :
    Licensed r (ledger r gap n k) (ledger r gap n (k+1)) := by
  obtain ⟨diff,c,f,h,g⟩ := ticket_above_floor r n k less
  refine ⟨fun eq => diff (List.cons.inj eq).2, (r+1+gap)::c, ?_, .later _ h,.later _ g⟩
  intro q mem
  rcases List.mem_cons.mp mem with eq | tail
  · omega
  exact f q tail

theorem season_route (r gap n k : Nat) (le : k ≤ n) :
    Route (ledger r gap n 0) (ledger r gap n k) := by
  induction k with
  | zero => exact .stay _
  | succ k ih =>
    exact append_route (ih (by omega))
      (.next (floor_both (still_licensed r gap n k le)).1 (.stay _))

theorem no_debit (r gap n k : Nat) (le : k ≤ n) :
    total (ledger r gap n 0) = total (ledger r gap n k) ∧
    ∀ p, Buy r p (ledger r gap n 0) ↔ Buy r p (ledger r gap n k) :=
  ⟨(route_size (season_route r gap n k le)).2, fun _ => Iff.rfl⟩

def Match (r : Nat) (l : Holdings) :=
  ∀ bid, bid ≤ pot r l → ∃ counter, counter ≤ wallet r l ∧ bid ≤ counter

theorem threshold (r gap n k : Nat) :
    Match r (ledger r gap n k) ↔ k ≤ gap := by
  unfold Match
  have w : wallet r (ledger r gap n k) = 1+gap := by simp [wallet,ledger]; omega
  have t : pot r (ledger r gap n k) = 1+k := by simp [pot,ledger,gate]; omega
  rw [w,t]
  constructor
  · intro h
    obtain ⟨_,a,b⟩ := h _ (Nat.le_refl _)
    omega
  intro h bid affordable
  exact ⟨bid,by omega,Nat.le_refl _⟩

theorem crossing_ticket (r gap n : Nat) (crowd : gap < n) :
    Licensed r (ledger r gap n gap) (ledger r gap n (gap+1)) ∧
    (∀ p, Buy r p (ledger r gap n gap) ↔ Buy r p (ledger r gap n (gap+1))) ∧
    Match r (ledger r gap n gap) ∧ ¬ Match r (ledger r gap n (gap+1)) ∧
    ¬ Preserved (Match r) := by
  have lic := still_licensed r gap n gap crowd
  have before := (threshold r gap n gap).mpr (Nat.le_refl gap)
  have after := mt (threshold r gap n (gap+1)).mp (by omega)
  exact ⟨lic, fun _ => Iff.rfl,before,after, fun pre => after (pre _ _ before (floor_both lic).1)⟩

def Insulated (cap r : Nat) (l : Holdings) :=
  ∀ bid, bid ≤ pot r l → bid ≤ cap → ∃ counter, counter ≤ wallet r l ∧
    counter ≤ cap ∧ bid ≤ counter

theorem use_limit (cap r gap n k : Nat) :
    Insulated cap r (ledger r gap n k) ↔ k ≤ gap ∨ cap ≤ 1+gap := by
  unfold Insulated
  have w : wallet r (ledger r gap n k) = 1+gap := by simp [wallet,ledger]; omega
  have t : pot r (ledger r gap n k) = 1+k := by simp [pot,ledger,gate]; omega
  rw [w,t]
  constructor
  · intro h
    obtain ⟨_,a,_,b⟩ := h (min (1+k) cap) (by omega) (by omega)
    omega
  intro h bid affordable small
  exact ⟨bid,by omega,small,Nat.le_refl _⟩

theorem policy_choice (r gap n : Nat) (crowd : gap < n) :
    Route (ledger r gap n 0) (ledger r gap n n) ∧
    ¬ Match r (ledger r gap n n) ∧
    (∀ k, k ≤ n → Insulated (1+gap) r (ledger r gap n k)) ∧
    ¬ Insulated (2+gap) r (ledger r gap n n) :=
  ⟨season_route _ _ _ _ (Nat.le_refl _), mt (threshold _ _ _ _).mp (by omega),
    fun k _ => (use_limit _ _ _ _ _).mpr (Or.inr (Nat.le_refl _)),
    mt (use_limit _ _ _ _ _).mp (by omega)⟩
inductive Market where
  | posted | several | pooled

def Access (m : Market) (price : Nat) (l : Holdings) : Prop :=
  price ≤ l.headD 0 ∧ match m with
    | .posted => True
    | .several => ∀ a ∈ l.tail, a < price
    | .pooled => total l.tail < price

theorem pooling (r gap n k price : Nat) (h : k ≤ n) :
    Access .pooled price (ledger r gap n 0) ↔ Access .pooled price (ledger r gap n k) := by
  have eq := (no_debit r gap n k h).1
  simp only [ledger,total] at eq
  simp only [Access,ledger,List.headD_cons,List.tail_cons]
  omega

theorem one_property :
    ledger 1 1 1 0 = [3,2,2] ∧ ledger 1 1 1 1 = [3,3,1] ∧
    Licensed 1 [3,2,2] [3,3,1] ∧
    Access .several 3 [3,2,2] ∧ ¬ Access .several 3 [3,3,1] ∧
    Access .posted 3 [3,2,2] ∧ Access .posted 3 [3,3,1] ∧
    ¬ Access .pooled 3 [3,2,2] ∧ ¬ Access .pooled 3 [3,3,1] ∧
    Match 1 [3,3,1] := by
  refine ⟨rfl,rfl,still_licensed 1 1 1 0 (by decide),?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Access]
  · simp [Access]
  · simp [Access]
  · simp [Access]
  · simp [Access,total]
  · simp [Access,total]
  exact (threshold 1 1 1 1).mpr (by decide)

theorem loss_window (r gap n k price : Nat) (_hk : k ≤ n) :
    Access .several price (ledger r gap n 0) ∧
    ¬ Access .several price (ledger r gap n k) ↔
      r+1 < price ∧ price ≤ r+1+gap ∧ price ≤ r+1+k := by
  simp only [Access,ledger,List.headD_cons,List.tail_cons,gate,List.mem_cons,
    List.mem_append,List.mem_replicate]
  constructor
  · rintro ⟨⟨p,h⟩,bad⟩
    have start := h _ (Or.inl rfl)
    refine ⟨start,p,?_⟩
    apply Classical.byContradiction
    intro small
    exact bad ⟨p, by intro a ha; omega⟩
  rintro ⟨start,p,e⟩
  exact ⟨⟨p,by intro a ha; omega⟩,fun h => Nat.not_lt_of_le e (h.2 _ (Or.inl rfl))⟩
end Boundary

/-!
## Related arguments

What does each fan authorize by putting a quarter into Wilt Chamberlain’s box?
-/

namespace Exchange
open Reconstruction

-- Benefit is net of ticket price. A marginal burden falls on each fan
-- for every quarter that the player accumulates.
def individual (benefit harm others : Nat) :=
  others * harm + benefit > (others+1)*harm
def convention (benefit harm fans : Nat) := benefit < fans*harm

theorem margin (benefit harm : Nat) :
    (∀ k, individual benefit harm k) ↔ harm < benefit := by
  simp [individual,Nat.add_mul]

theorem conflict (harm fans : Nat) :
    (∃ b, (∀ k, individual b harm k) ∧ convention b harm fans) ↔
      harm+1 < fans*harm := by
  simp only [margin,convention]
  constructor
  · rintro ⟨b,a,c⟩; omega
  exact fun h => ⟨harm+1,by omega,h⟩

theorem willingly (b d base fans : Nat) (personal : d < b) (joint : b < fans*d) :
    (∀ k, k < fans → individual b d k ∧ Licensed base
      (gate base fans k) (gate base fans (k+1))) ∧
    convention b d fans ∧ ¬EqualShares (gate base fans fans) ∧
    (∀ J, Preserved J → J (gate base fans 0) → J (gate base fans fans)) := by
  have nonzero : 0 < fans := by
    cases fans
    · simp at joint
    omega
  exact ⟨fun k avail => ⟨(margin b d).mpr personal k,ticket_above_floor _ _ _ avail⟩,
    joint, (chamberlain base fans nonzero).2.1,
    fun J free => season_justice J free base fans⟩

abbrev Choices := Bool × Bool
def own (i : Bool) (x : Choices) := if i then x.2 else x.1
def count (x : Choices) := x.1.toNat + x.2.toNat
def payoff (i : Bool) (x : Choices) := 3*(own i x).toNat + 2*(2-count x)
def nonePay : Choices := (false,false)
def onePays : Choices := (true,false)
def bothPay : Choices := (true,true)

def changeOwn (i : Bool) (x : Choices) (buy : Bool) : Choices :=
  if i then (x.1,buy) else (buy,x.2)
def best (x : Choices) :=
  ∀ i j, payoff i (changeOwn i x j) ≤ payoff i x
def unanimous (x y : Choices) := ∀ i, payoff i y < payoff i x

theorem informed :
    (∀ x, best x ↔ x = bothPay) ∧ unanimous nonePay bothPay ∧
      ¬unanimous onePays nonePay ∧ ¬unanimous bothPay onePays := by
  simp [best,unanimous,payoff,own,count,changeOwn,onePays,nonePay,bothPay]

abbrev Ranking := Choices → Choices → Prop

def priority (R : Ranking) :=
  ∀ i x y, own (!i) x = own (!i) y → payoff i y < payoff i x → R x y
def pareto (R : Ranking) := ∀ x y, unanimous x y → R x y
def unbeaten (R : Ranking) (menu : List Choices) :=
  ∃ x ∈ menu, ∀ y ∈ menu, ¬R y x
def chainMenu := [nonePay,onePays,bothPay]

theorem sen {R : Ranking} (liberty : priority R) (pa : pareto R) :
    ¬unbeaten R chainMenu := by
  rintro ⟨x,h,top⟩
  simp [chainMenu] at h
  rcases h with rfl|rfl|rfl
  · exact top onePays (by simp [chainMenu]) (liberty false _ _ rfl (by decide))
  · exact top bothPay (by simp [chainMenu]) (liberty true _ _ rfl (by decide))
  exact top nonePay (by simp [chainMenu]) (pa _ _ informed.2.1)

def jointPay (x : Choices) := payoff false x + payoff true x
def jointRank : Ranking := fun x y => jointPay x > jointPay y
def attendance : Ranking := fun x y => count x > count y

theorem separate :
    pareto jointRank ∧ unbeaten jointRank chainMenu ∧
    priority attendance ∧ unbeaten attendance chainMenu ∧
    (∀ x y, unanimous x y → count y < count x → attendance x y) ∧
    ¬pareto attendance ∧ ¬priority jointRank := by
  have first : pareto jointRank := by
    intro x y h
    exact Nat.add_lt_add (h false) (h true)
  have second : priority attendance := by
    simp [priority,attendance,count,payoff,own]
  have top : unbeaten jointRank chainMenu := by
    refine ⟨nonePay,by simp [chainMenu],?_⟩
    simp [chainMenu,jointRank,jointPay,nonePay,bothPay,onePays,payoff,count,own]
  have sold : unbeaten attendance chainMenu := by
    refine ⟨bothPay,by simp [chainMenu],?_⟩
    simp [chainMenu,attendance,count,nonePay,onePays,bothPay]
  exact ⟨first, top, second, sold, fun _ _ _ => id, fun p => sen second p sold,
    fun l => sen l first top⟩

-- Each fan can fix their ticket decision independently. Assess the remaining
-- alternatives by a separate ranking.
def compatible (decision x : Choices) := ∀ i, own i x = own i decision

theorem exercise (decision : Choices) :
    compatible decision decision ∧ ∀ x, compatible decision x →
      x = decision ∧ ¬jointRank x decision := by
  refine ⟨fun _ => rfl, ?_⟩
  intro x h
  have eq := Prod.ext (show x.1 = decision.1 from h false)
    (show x.2 = decision.2 from h true)
  subst x
  exact ⟨rfl,Nat.lt_irrefl _⟩

theorem constrained :
    best bothPay ∧ unanimous nonePay bothPay ∧ jointRank nonePay bothPay ∧
    ¬compatible bothPay nonePay ∧ compatible bothPay bothPay := by
  exact ⟨(informed.1 _).mpr rfl,informed.2.1,separate.1 _ _ informed.2.1,
    fun h => Bool.noConfusion (h false), (exercise _).1⟩

-- The cost is measured in the same units as the net gain from attending.
def net (fee : Nat) (i : Bool) (x : Choices) : Int :=
  (payoff i x : Int) - (if own i x then (fee:Int) else 0)
def stable (fee : Nat) (x : Choices) :=
  ∀ i j, net fee i (changeOwn i x j) ≤ net fee i x

theorem binding (fee : Nat) (x : Choices) :
    stable fee x ↔ fee = 1 ∨ (fee = 0 ∧ x = bothPay) ∨ (1 < fee ∧ x = nonePay) := by
  rcases x with ⟨u,v⟩
  cases u <;> cases v <;> simp [stable, net, changeOwn, count, payoff, own, bothPay,
    nonePay] <;> omega

-- The player can offer a season only at or above his chosen reservation.
-- Withholding part of gross receipts leaves attendance fixed.
def canPlay (n reserve keep : Nat) := reserve ≤ keep ∧ keep ≤ n
def lowerBurden (n keep : Nat) := 2 * keep < 2 * n

theorem alternative (n reserve : Nat) :
    (∃ k, canPlay n reserve k ∧ lowerBurden n k) ↔ reserve < n := by
  simp only [canPlay,lowerBurden]
  constructor
  · rintro ⟨k, a,b⟩; omega
  intro low
  exact ⟨reserve,by omega⟩

-- A separate question of title. The player signs in advance, or consents
-- to a later gift. A vote of spectators alone is insufficient by this rule.
structure Terms where
  signed : Bool
  later : Bool
  majority : Bool
  assigned : Nat

def claim (t : Terms) := if t.signed || t.later then t.assigned else 0
def held (n : Nat) (t : Terms) := n - claim t
def rebate (t : Terms) := t.assigned ≤ claim t
def byVote (t : Terms) := t.majority || t.signed || t.later

def charter (k : Nat) : Terms := ⟨true,false,true,k⟩
def fansOnly (k : Nat) : Terms := ⟨false,false,true,k⟩
def donation (k : Nat) : Terms := ⟨false,true,false,k⟩

theorem claims (n k : Nat) (pos : 0 < k) (bound : k ≤ n) :
    rebate (charter k) ∧ rebate (donation k) ∧ ¬rebate (fansOnly k) ∧
    byVote (fansOnly k) ∧ held n (charter k) = held n (donation k) ∧
    held n (charter k) < held n (fansOnly k) := by
  simp [rebate,byVote,held,claim,charter,fansOnly,donation]
  omega

def gross (base n : Nat) (_ : Terms) := gate base n n

theorem same_box (base n k : Nat) (pos : 0 < k) (bound : k ≤ n) :
    Route (gate base n 0) (gross base n (fansOnly k)) ∧
    Route (gate base n 0) (gross base n (charter k)) ∧
    ¬∃ J : Holdings → Prop, ∀ t, t.assigned = k → (J (gross base n t) ↔ rebate t) := by
  refine ⟨season base n n (by omega),season base n n (by omega),?_⟩
  rintro ⟨J, reads⟩
  have both := claims n k pos bound
  exact both.2.2.1 ((reads (fansOnly k) rfl).mp ((reads (charter k) rfl).mpr both.1))

theorem deal :
    canPlay 2 1 (held 2 (charter 1)) ∧ lowerBurden 2 (held 2 (charter 1)) ∧
    ¬canPlay 2 2 (held 2 (charter 1)) ∧ canPlay 2 2 (held 2 (fansOnly 1)) ∧
    ¬lowerBurden 2 (held 2 (fansOnly 1)) := by
  simp [held,claim,charter,fansOnly,canPlay,lowerBurden]

-- Record the team's account first. The settlement ledger records what
-- was actually moved, even if the move lacked authorization.
def before (base n : Nat) := 0 :: gate base n 0
def box (base n : Nat) := 0 :: gate base n n
def paid (base n k : Nat) := k :: (base+1+(n-k)) :: List.replicate n base

theorem move_to_team (base n k : Nat) (bound : k < n) :
    Move (paid base n k) (paid base n (k+1)) := by
  have eq : base+1+(n-k) = (base+1+(n-(k+1)))+1 := by omega
  unfold paid
  rw [eq]
  exact ⟨by simp,_,.later k (.here _ _),.here _ _⟩

theorem settlement (base n k : Nat) (bound : k ≤ n) :
    Route (before base n) (box base n) ∧ Route (box base n) (paid base n k) := by
  refine ⟨connected.mpr ?_,?_⟩
  · have eq := route_size (season base n n (Nat.le_refl _))
    simp [before,box,total,eq.1,eq.2]
  induction k with
  | zero =>
    have e : box base n = paid base n 0 := by simp [box,paid,gate]
    rw [e]; exact .stay _
  | succ k ih =>
    exact append_route (ih (by omega)) (.next (move_to_team base n k bound) (.stay _))

theorem withdrawal (base n k : Nat) (pos : 0 < k) (bound : k ≤ n)
    (J : Holdings → Prop) (openMoves : Preserved J) (start : J (before base n)) :
    J (box base n) ∧ J (paid base n k) ∧
    ¬(∀ t, t.assigned = k → J (paid base n t.assigned) → rebate t) := by
  have plans := settlement base n k bound
  have collected := along openMoves plans.1 start
  have direct := along openMoves plans.2 collected
  exact ⟨collected,direct,fun h => (claims n k pos bound).2.2.1 (h (fansOnly k) rfl direct)⟩

end Exchange

end Philosophy.Arguments.Chamberlain
end
