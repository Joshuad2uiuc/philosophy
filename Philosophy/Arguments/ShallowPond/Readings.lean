module

public import Philosophy.Arguments.ShallowPond.Reconstruction

/-!
# Singer — The shallow pond

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ShallowPond

/-!
## Alternative premises

Can dividing one appeal into instalments increase the obligatory gift?
-/

namespace Alternatives
open Reconstruction

-- A finite schedule partitions donor capacity. The remaining need is
-- updated by actual gifts, including voluntary gifts above the minimum.
def allowed (reset : Bool) : List Nat → Nat → Nat → Nat → Prop
  | [], _, _, t => t = 0
  | c :: cs, k, r, t =>
    ∃ g rest, widest (fund 0 0 r 0 c k) g ∧
      allowed reset cs (if reset then k else k-g) (r-g) rest ∧ t = g + rest

def floorGift (reset : Bool) : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | c :: cs, k, r =>
    let g := min c (min k r)
    g + floorGift reset cs (if reset then k else k-g) (r-g)

theorem realized (reset : Bool) (cs : List Nat) (k r : Nat) :
    allowed reset cs k r (floorGift reset cs k r) := by
  induction cs generalizing k r with
  | nil => rfl
  | cons c cs ih =>
    refine ⟨min c (min k r),_,⟨?_,?_⟩,ih _ _,rfl⟩
    · exact Nat.min_le_left _ _
    · rw [fund_opportunity]
      omega

def budget (reset : Bool) (cs : List Nat) (k : Nat) :=
  if reset then (cs.map (min k)).sum else min k cs.sum

theorem evaluation (reset : Bool) (cs : List Nat) (k r : Nat) :
    floorGift reset cs k r = min r (budget reset cs k) := by
  induction cs generalizing k r with
  | nil => simp [floorGift,budget]
  | cons c cs ih =>
    rw [floorGift]
    dsimp only
    rw [ih]
    cases reset <;> simp [budget] <;> omega

theorem lower (reset : Bool) (cs : List Nat) (k r t : Nat)
    (ok : allowed reset cs k r t) :
    min r (budget reset cs k) ≤ t := by
  induction cs generalizing k r t with
  | nil => simp [budget]
  | cons c cs ih =>
    obtain ⟨g,rest,permitted,tail,rfl⟩ := ok
    have h := (fund_threshold 0 0 r 0 c k (min c (min k r))).mpr
      (by simp) _ (feasible _) g permitted
    have h' := ih _ _ _ tail
    cases reset <;> simp [budget] at h' ⊢ <;> omega

theorem schedules (cs : List Nat) (k need paid t : Nat) :
    (∀ n, allowed false cs k (need-paid) n → t ≤ n) ↔
      Requires (fund 0 0 need paid cs.sum k) t := by
  rw [fund_threshold]
  constructor
  · intro h
    have u := h _ (realized false cs k (need-paid))
    rw [evaluation] at u
    simp [budget] at u
    omega
  · intro h n ok
    have u := lower _ _ _ _ _ ok
    simp [budget] at u
    omega

theorem split :
    floorGift true [10] 5 10 = 5 ∧
    floorGift true (List.replicate 10 1) 5 10 = 10 ∧
    floorGift false (List.replicate 10 1) 5 10 = 5 := by decide
end Alternatives

/-!
## Boundary case

When should I commit a sixth pound before knowing whether another donor will pay?
-/

namespace Boundary
open Reconstruction

-- true is shortfall. Paid records what the other two donors delivered in time.
def paid (short : Bool) : Nat := if short then 9 else 10
def gift (send : Bool) : Nat := if send then 6 else 5

theorem need (s : Bool) : Requires (appeal 2 (paid s)) 6 ↔ s = true := by
  rw [sixth_unit]
  cases s <;> simp [paid]

def cost (s give : Bool) :=
  5 * (appeal 2 (paid s)).harm (gift give) + if give then 2 else 0

def total (k : Nat) (plan : Bool → Bool) :=
  k * cost true (plan true) + (5-k) * cost false (plan false)

def always (_ : Bool) := true
def never (_ : Bool) := false
def precaution (k : Nat) := k > 0 ∧ Requires (appeal 2 (paid true)) 6

theorem fixed (k : Nat) (valid : k ≤ 5) :
    (precaution k ↔ 0 < k) ∧
    (total k always < total k never ↔ 2 < k) ∧
    (total k always = total k never ↔ k = 2) := by
  simp only [precaution,need]
  simp [total,cost,gift,always,never,appeal,fund,paid]
  omega

theorem comparisons :
    ¬ precaution 0 ∧ precaution 1 ∧ precaution 3 ∧
    total 1 never < total 1 always ∧ total 2 always = total 2 never ∧
    total 3 always < total 3 never ∧ total 5 always < total 5 never :=
  ⟨fun h => (Nat.lt_irrefl 0) h.1, (fixed 1 (by decide)).1.mpr (by decide),
    (fixed 3 (by decide)).1.mpr (by decide), by decide, by decide, by decide, by decide⟩

def matchesNeed (plan : Bool → Bool) :=
  ∀ s, plan s = true ↔ Requires (appeal 2 (paid s)) 6

theorem timing (signal : Bool → Bool) :
    (∃ plan, matchesNeed (plan ∘ signal)) ↔ signal true ≠ signal false := by
  constructor
  · rintro ⟨plan,h⟩ eq
    have a : plan (signal true) = true := (h true).mpr ((need _).mpr rfl)
    have b := (need false).mp ((h false).mp (eq ▸ a : plan (signal false) = true))
    cases b
  · intro ne
    refine ⟨fun x => decide (x = signal true), ?_⟩
    intro s
    cases s <;> simp [need, Ne.symm ne]

theorem best (k : Nat) (risk : 0 < k) (uncertain : k < 5) (plan : Bool → Bool) :
    total k id ≤ total k plan ∧
    (total k id = total k plan ↔ matchesNeed plan) := by
  simp only [total,id_eq,matchesNeed,need,Bool.forall_bool]
  cases h : plan true <;> cases g : plan false <;>
    simp [cost,appeal,fund,paid,gift] <;> omega

-- Reserve the full price at commitment and never refund unused credit.
def reserved (k : Nat) := total k id + 2*(5-k)

theorem price (k : Nat) (valid : k ≤ 5) :
    reserved k = total k always ∧ (reserved k < total k never ↔ 2 < k) ∧
    (total k id < total k never ↔ 0 < k) := by
  simp [reserved,total,cost,appeal,fund,paid,gift,always,never]
  omega

theorem ceiling :
    (¬ ∃ n, capped (appeal 2 9) 5 n) ∧
    widest (fund 10000 2 15 9 10 5) 5 ∧ widest (fund 10000 2 15 9 10 5) 6 ∧
    ¬ Requires (fund 10000 2 15 9 10 5) 6 ∧ Requires (appeal 2 9) 6 := by
  have h := compliance_conflict 2 9 (by decide)
  refine ⟨h.1,h.2,⟨by decide,?_⟩,?_,(sixth_unit _ _).mpr (by decide)⟩
  · rw [fund_opportunity]; decide
  · rw [fund_threshold]; decide
end Boundary

/-!
## Related arguments

If other people’s contributions still leave a shortfall, must I give a sixth pound to an
indivisible project?
-/

namespace Exchange
open Reconstruction

-- An indivisible relief project. An extra pound may unlock matched gifts.
def project (need paid matched cap : Nat) : Rescue :=
  ⟨10000,2,cap,fun n => if need ≤ paid+n+(if 6 ≤ n then matched else 0)
    then 0 else 1, fun _ _ => True⟩

theorem point (need paid m : Nat) :
    Requires (project need paid m 6) 6 ↔ paid+5 < need ∧ need ≤ paid+6+m := by
  rw [requires_iff]
  constructor
  · intro h
    obtain ⟨k,g,l,q,_⟩ := h 5 (by decide)
    change k ≤ 6 at l
    have : k = 6 := by omega
    subst k
    simp [project] at q
    split at q <;> split at q <;> omega
  · intro h n hn
    refine ⟨6,hn,Nat.le_refl _,?_,True.intro⟩
    simp [project,h.2,Nat.not_le_of_lt hn,show ¬ need ≤ paid+n by omega]

theorem contrast :
    Requires (fund 10000 2 15 8 6 6) 6 ∧
    ¬Requires (project 15 8 0 6) 6 ∧
    Requires (project 15 9 0 6) 6 ∧
    ¬Requires (project 15 10 0 6) 6 ∧
    Requires (project 15 8 1 6) 6 ∧
    ¬Requires (project 15 7 1 6) 6 := by
  simp only [fund_threshold,point]
  decide

theorem bundle :
    Requires (project 15 8 0 7) 7 ∧
    (project 15 8 0 7).harm 5 = (project 15 8 0 7).harm 6 := by
  rw [requires_iff]
  refine ⟨fun n h => ⟨7,h,Nat.le_refl _,?_,True.intro⟩,rfl⟩
  simp [project,show ¬15 ≤ 8+n by omega]

-- Possible totals from other donors at the time of my choice.
def helps (C : Nat → Prop) (need : Nat) :=
  (∃ p, C p ∧ p+5 < need) ∧ (∃ p, C p ∧ need ≤ p+6)
def pivotal (C : Nat → Prop) (need : Nat) :=
  ∃ p, C p ∧ Requires (project need p 0 6) 6

theorem gap (C : Nat → Prop) (need : Nat) :
    pivotal C need ↔ ∃ p, C p ∧ p+6 = need := by
  simp only [pivotal,point]
  constructor <;> rintro ⟨p,h,w⟩ <;> exact ⟨p,h,by omega⟩

theorem spacing (C : Nat → Prop) :
    (∀ k, helps C (k+6) ↔ pivotal C (k+6)) ↔
    ∀ a b k, C a → C b → a ≤ k → k ≤ b → C k := by
  constructor
  · intro h a b k ha hb l u
    obtain ⟨p,hp,e⟩ := (gap C _).mp ((h k).mp ⟨⟨a,ha,by omega⟩,⟨b,hb,by omega⟩⟩)
    rwa [show k = p by omega]
  · intro h k
    rw [gap]
    constructor
    · rintro ⟨⟨a,ha,l⟩,⟨b,hb,u⟩⟩
      exact ⟨k,h a b k ha hb (by omega) (by omega),rfl⟩
    · rintro ⟨p,hp,e⟩
      exact ⟨⟨p,hp,by omega⟩,⟨p,hp,by omega⟩⟩

def paired (p : Nat) := p = 8 ∨ p = 10
def independent (p : Nat) := 8 ≤ p ∧ p ≤ 10
def certain (p : Nat) (q : Nat) := p = q

theorem cooperation :
    helps paired 15 ∧ ¬ pivotal paired 15 ∧
    (∀ p, paired p → (project 15 p 0 6).harm 5 = (project 15 p 0 6).harm 6) ∧
    (project 15 8 0 6).harm 6 = 1 ∧ (project 15 10 0 6).harm 6 = 0 ∧
    helps independent 15 ∧ pivotal independent 15 ∧
    ¬helps (certain 8) 15 ∧ ¬helps (certain 10) 15 ∧ helps (certain 9) 15 := by
  simp only [gap,helps,certain,paired,independent]
  refine ⟨⟨⟨8,.inl rfl,by decide⟩,⟨10,.inr rfl,by decide⟩⟩,?_,?_,rfl,rfl,
    ⟨⟨8,by decide,by decide⟩,⟨10,by decide,by decide⟩⟩,⟨9,by decide,rfl⟩,?_,?_,?_⟩
  · rintro ⟨p,h,e⟩
    omega
  · rintro p (rfl|rfl) <;> rfl
  all_goals simp

-- Compare an outcome requirement with an extra norm of participation.
def takesPart (C : Nat → Prop) (need p n : Nat) :=
  widest (project need p 0 6) n ∧ (helps C need → 6 ≤ n)

theorem addition (C : Nat → Prop) (need p : Nat) :
    Respects (project need p 0 6) (takesPart C need p) ∧
    ((∀ n, takesPart C need p n → 6 ≤ n) ↔
      helps C need ∨ Requires (project need p 0 6) 6) := by
  have top : widest (project need p 0 6) 6 := by
    refine ⟨Nat.le_refl _,?_⟩
    rintro ⟨m,h,b,_⟩
    exact (Nat.not_le_of_lt h) b
  refine ⟨⟨⟨6,top,fun _ => Nat.le_refl _⟩,fun _ h => h.1⟩,?_,?_⟩
  · intro h
    by_cases e : helps C need
    · exact .inl e
    · exact .inr (fun _ ok n a => h n ⟨ok.2 n a, fun f => (e f).elim⟩)
  · rintro (h|h) n j
    · exact j.2 h
    · exact h _ (feasible _) n j.1

theorem transfer (C : Nat → Prop) (need p : Nat) (h : C p) :
    (∀ n, takesPart C need p n → 6 ≤ n) ↔ helps C need := by
  rw [(addition C need p).2]
  exact ⟨fun k => k.elim id (fun r => ⟨⟨p,h,((point ..).mp r).1⟩,
    ⟨p,h,((point ..).mp r).2⟩⟩),Or.inl⟩
end Exchange

end Philosophy.Arguments.ShallowPond
end
