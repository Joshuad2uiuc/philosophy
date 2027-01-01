module

public import Philosophy.Arguments.ImitationGame.Reconstruction

/-!
# Turing — The imitation game

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ImitationGame

/-!
## Alternative premises

Do matching reply frequencies and matching response times prevent identification?
-/

namespace Alternatives
open Reconstruction
abbrev Record := Bool × Bool
def X : List Record := [(false,false),(true,true)]
def Y : List Record := [(false,true),(true,false)]
def ticks (w : Record) : Nat := if w.2 then 2 else 1
def observe (clock : Bool → Bool) : Step Record Bool :=
  fun w time => (if time then clock w.2 else w.1,w)
def projected (clock : Bool → Bool) : Step Bool Bool :=
  fun bit time => (if time then clock true else bit,bit)

theorem budget :
    X.map Prod.fst = Y.map Prod.fst ∧ X.map ticks = (Y.map ticks).reverse ∧
    (∀ w, ticks w ≤ 2) ∧ noAdvantage (observe id) X Y 1 := by
  refine ⟨rfl,rfl,?_,(interrogation_criterion (observe id) X Y rfl 1).mpr ?_⟩
  · intro w
    unfold ticks
    split <;> decide
  · intro t ht
    match t with
    | [] => rfl
    | [(q,b)] => cases q <;> cases b <;> rfl
    | _ :: _ :: _ => simp at ht

def compareBits (c : Bool → Bool) : Judge Bool :=
  .ask false (.ask true (.guess (!(c false))) (.guess (c false)))
             (.ask true (.guess (!(c true))) (.guess (c true)))

theorem paired (c : Bool → Bool) (h : c false ≠ c true) :
    depth (compareBits c) = 2 ∧ correct (observe c) X Y (compareBits c) = 4 := by
  refine ⟨rfl,?_⟩
  cases a : c false <;> cases b : c true <;>
    simp [a,b] at h <;>
    simp [correct,compareBits,reverseVerdict,countX,X,Y,branch,observe,a,b]

theorem hidden (c : Bool → Bool) (h : c false = c true) (t : Judge Bool) :
    correct (observe c) X Y t = 2 := by
  have sim : Simulates (observe c) (projected c) Prod.fst := by
    rintro ⟨bit,time⟩ q
    cases time <;> cases q <;> simp [projected,observe,h]
  rw [baseline_parity sim X Y t]
  exact complement (projected c) t [false,true]

theorem timing_criterion (c : Bool → Bool) :
    noAdvantage (observe c) X Y 2 ↔ c false = c true := by
  constructor
  · intro none
    apply Classical.byContradiction
    intro ne
    obtain ⟨d,s⟩ := paired c ne
    have bad := none (compareBits c) (Nat.le_of_eq d)
    rw [s] at bad
    exact (by decide : ¬4 ≤ 2) bad
  · intro h t _
    exact Nat.le_of_eq (hidden c h t)

end Alternatives

/-!
## Boundary case

If every judge scores equally in the two imitation games, could a judge still tell which game
is being played?
-/

namespace Boundary
open Reconstruction
variable {W V Q : Type}

def Match (s : Step W Q) (x y : List W) (r : Step V Q) (u v : List V) (n : Nat) :=
  ∀ j, depth j ≤ n → correct s x y j = correct r u v j
def Contrast (s : Step W Q) (x y : List W) (r : Step V Q) (u v : List V) (n : Nat) :=
  ∀ p : List (Q × Bool), p.length ≤ n → traceCount s p x + traceCount r p v =
    traceCount s p y + traceCount r p u

theorem tally (s : Step W Q) (x y : List W) (r : Step V Q) (u v : List V) (n : Nat)
    (good : Contrast s x y r u v n) (j : Judge Q) (lim : depth j ≤ n) :
    countX s j x + countX r j v = countX s j y + countX r j u := by
  induction j generalizing x y u v n with
  | guess b =>
    cases b
    · rfl
    · exact good [] (Nat.zero_le n)
  | ask q _ _ l h =>
    simp only [depth] at lim
    have part (b : Bool) : Contrast s (branch s q b x) (branch s q b y)
        r (branch r q b u) (branch r q b v) (n-1) :=
      fun p hp => good ((q,b)::p) (by simp only [List.length_cons]; omega)
    have a := l _ _ _ _ _ (part false) (by omega)
    have b := h _ _ _ _ _ (part true) (by omega)
    simp only [countX]
    omega

theorem criterion (s : Step W Q) (x y : List W) (r : Step V Q) (u v : List V) (n : Nat) :
    Match s x y r u v n ↔ y.length = v.length ∧ Contrast s x y r u v n := by
  constructor
  · intro h
    have hy : y.length = v.length := by
      simpa [correct, countX, reverseVerdict] using h (.guess false) (Nat.zero_le n)
    refine ⟨hy,?_⟩
    intro p hp
    have e := h (detector p) (by rw [(detects s p x).1]; exact hp)
    unfold correct at e
    have a := complement s (detector p) y
    have b := complement r (detector p) v
    rw [(detects s p x).2, (detects r p u).2] at e
    rw [(detects s p y).2] at a
    rw [(detects r p v).2] at b
    omega
  · rintro ⟨hy,g⟩ j hj
    have a := tally _ _ _ _ _ _ _ g j hj
    have b := complement s j y
    have c := complement r j v
    unfold correct
    omega

def extra (s : Step W Q) (x y : List W) (j : Judge Q) :=
  correct s x y j + countX s j x

theorem two_scores (s : Step W Q) (x y u v : List W) (n : Nat) :
    (Match s x y s u v n ∧
      ∀ j, depth j ≤ n → extra s x y j = extra s u v j) ↔
    agrees s x u n ∧ agrees s y v n := by
  constructor
  · rintro ⟨m,d⟩
    have e := (criterion _ _ _ _ _ _ _).mp m
    have first : agrees s x u n := by
      intro p hp
      have hj : depth (detector p) ≤ n := by rw [(detects s p x).1]; exact hp
      have he := d _ hj
      unfold extra at he
      rw [m _ hj,(detects s p x).2,(detects s p u).2] at he
      omega
    refine ⟨first,fun p hp => ?_⟩
    have f := first p hp
    have g := e.2 p hp
    omega
  · rintro ⟨a,b⟩
    have m : Match s x y s u v n := by
      intro j d
      unfold correct
      rw [same_tally _ _ _ _ a j d,same_tally _ _ _ _ b _ (by rw [reverse_depth]; exact d)]
    exact ⟨m, fun j d => by unfold extra; rw [m j d,same_tally _ _ _ _ a j d]⟩

theorem add_trial (s : Step W Q) (j : Judge Q) (w : W) (xs : List W) :
    countX s j (w::xs) = countX s j [w] + countX s j xs := by
  induction j generalizing w xs with
  | guess b => cases b <;> simp [countX,Nat.add_comm]
  | ask q a b ih jh =>
    have ez (k : Judge Q) : countX s k [] = 0 := by
      have h := complement s k []
      simp only [List.length_nil] at h
      omega
    have left := ih (s w q).2 (branch s q false xs)
    have right := jh (s w q).2 (branch s q true xs)
    cases h : (s w q).1 <;> simp [countX,branch,h,ez] <;> omega

abbrev Wire := Bool × Bool
def read : Step Wire Bool := fun w q => (if q then w.2 else w.1,w)
def X : List Wire := [(false,true),(true,false),(true,false),(true,true)]
def U : List Wire := [(false,false),(true,false),(true,true),(true,true)]
def Y := X.map Prod.swap
def V' := U.map Prod.swap
def pick : Judge Bool := .ask false (.guess false) (.guess true)
def unequal : Judge Bool := .ask false
  (.ask true (.guess false) (.guess true))
  (.ask true (.guess true) (.guess false))

theorem exchange (n : Nat) : Match read X Y read U V' n := by
  intro j _
  have a := complement read j Y
  have b := complement read j V'
  have h : countX read j X + countX read j V' = countX read j Y + countX read j U := by
    have add (w : Wire) (z : Wire) (ws : List Wire) :=
      add_trial read j w (z::ws)
    simp only [X,Y,U,V',List.map_cons,List.map_nil,Prod.swap,add]
    omega
  have e : Y.length = V'.length := rfl
  unfold correct
  omega

theorem probe :
    correct read X Y pick = 5 ∧ correct read U V' pick = 5 ∧
    correct read X Y unequal = 4 ∧ correct read U V' unequal = 4 ∧
    extra read X Y unequal = 7 ∧ extra read U V' unequal = 5 ∧
    correct read (X ++ Y) (U ++ V') unequal = 12 ∧
    ¬ noAdvantage read X Y 1 ∧ ¬ noAdvantage read U V' 1 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun h => ?_,fun h => ?_⟩
  · exact (by decide : ¬ (5 ≤ 4)) (h pick (by decide))
  · exact (by decide : ¬ (5 ≤ 4)) (h pick (by decide))

theorem control :
    agrees read X U 1 ∧ agrees read Y V' 1 ∧
    noAdvantage read (X ++ Y) (U ++ V') 1 ∧
    ¬ agrees read X U 2 := by
  refine ⟨?_,?_,(interrogation_criterion read (X ++ Y) (U ++ V') rfl 1).mpr ?_,?_⟩
  · intro p h
    match p with
    | [] => rfl
    | [(q,b)] => cases q <;> cases b <;> rfl
    | _::_::_ => simp at h
  · intro p h
    match p with
    | [] => rfl
    | [(q,b)] => cases q <;> cases b <;> rfl
    | _::_::_ => simp at h
  · intro p h
    match p with
    | [] => rfl
    | [(q,b)] => cases q <;> cases b <;> rfl
    | _::_::_ => simp at h
  · intro h
    exact (by decide : (0:Nat) ≠ 1) (h [(false,false),(true,false)] (by decide))
end Boundary

/-!
## Related arguments

When does matching a human imitator against the same helper prevent a judge from picking out a
machine beside a human?
-/

namespace Exchange
open Reconstruction

variable {A Q : Type}
def pair (s : Step A Q) : Step (A × A) (Bool × Q)
  | (x,y),(false,q) => ((s x q).1, (s x q).2,y)
  | (x,y),(true,q) => ((s y q).1, x,(s y q).2)

def cross (xs ys : List A) := xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem size (xs ys : List A) : (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    unfold cross at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem joined {B R : Type} (s : Step B R) (xs ys : List B) (q : R) (b : Bool) :
    branch s q b (xs ++ ys) = branch s q b xs ++ branch s q b ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [branch,ih]; split <;> rfl

theorem left (s : Step A Q) (xs ys : List A) (q : Q) (b : Bool) :
    branch (pair s) (false,q) b (cross xs ys) = cross (branch s q b xs) ys := by
  have row (x : A) (zs : List A) :
      branch (pair s) (false,q) b (zs.map (fun y => (x,y))) =
        if (s x q).1 = b then zs.map (fun y => ((s x q).2,y)) else [] := by
    induction zs with
    | nil => simp [branch]
    | cons z zs ih => simp [branch,pair,ih]; split <;> rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold cross at *
    simp only [List.flatMap_cons,joined,row,ih,branch]
    split <;> rfl

theorem right (s : Step A Q) (xs ys : List A) (q : Q) (b : Bool) :
    branch (pair s) (true,q) b (cross xs ys) = cross xs (branch s q b ys) := by
  have row (x : A) (zs : List A) :
      branch (pair s) (true,q) b (zs.map (fun y => (x,y))) =
        (branch s q b zs).map (fun y => (x,y)) := by
    induction zs with
    | nil => rfl
    | cons z zs ih => simp [branch,pair,ih]; split <;> rfl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold cross at *
    simp only [List.flatMap_cons,joined,row,ih]

abbrev PathQ (Q : Type) := List ((Bool × Q) × Bool)
def onlySide (side : Bool) (p : PathQ Q) :=
  p.filterMap (fun x => if x.1.1 = side then some (x.1.2,x.2) else none)

theorem factors (s : Step A Q) (xs ys : List A) (p : PathQ Q) :
    traceCount (pair s) p (cross xs ys) =
    traceCount s (onlySide false p) xs * traceCount s (onlySide true p) ys := by
  induction p generalizing xs ys with
  | nil => exact size _ _
  | cons x p ih =>
    rcases x with ⟨⟨a,q⟩,b⟩
    unfold onlySide at *
    cases a <;> simp [traceCount,left,right,ih]

def compareAll (s : Step A Q) (m h b : List A) (n : Nat) :=
  ∀ j, depth j ≤ n → correct (pair s) (cross m b) (cross b m) j =
    correct (pair s) (cross h b) (cross b h) j

theorem recover (s : Step A Q) (m h b : List A) (n : Nat)
    (equal : m.length = h.length) (live : 0 < b.length) (par : compareAll s m h b n) :
    agrees s m h n := by
  intro u hu
  let p : PathQ Q := u.map (fun x => ((false,x.1),x.2))
  have l : p.length ≤ n := by simp [p,hu]
  have filt : onlySide false p = u ∧ onlySide true p = [] := by
    unfold p onlySide
    clear l hu
    induction u with
    | nil => exact ⟨rfl,rfl⟩
    | cons a u ih => simp [ih.1,ih.2]
  let j := detector p
  have score := par j (by rw [show depth j = p.length from (detects (pair s) p []).1]; exact l)
  have c := complement (pair s) j (cross b m)
  have d := complement (pair s) j (cross b h)
  have count (x : List A) (y : List A) :
      countX (pair s) j (cross x y) = traceCount s u x * y.length := by
    rw [(detects (pair s) p _).2,factors,filt.1,filt.2]
    rfl
  unfold correct at score
  simp only [count,size,equal] at score c d
  apply Nat.eq_of_mul_eq_mul_right live
  omega

theorem interleave (s : Step A Q) (m h b d : List A) (n : Nat)
    (mh : agrees s m h n) (bd : agrees s b d n) :
    agrees (pair s) (cross m b) (cross h d) n := by
  intro p hp
  have bound (a : Bool) : (onlySide a p).length ≤ n :=
    Nat.le_trans (List.length_filterMap_le _ _) hp
  rw [factors,factors,mh _ (bound false),bd _ (bound true)]

theorem direct (s : Step A Q) (m h b : List A) (n : Nat)
    (equal : m.length = h.length) (live : 0 < b.length) (par : compareAll s m h b n) :
    noAdvantage (pair s) (cross m h) (cross h m) n := by
  have a := recover s m h b n equal live par
  exact (interrogation_criterion _ _ _ (by rw [size,size,equal]) _).mpr
    (interleave _ _ _ _ _ _ a (fun u hu => (a u hu).symm))

theorem forward (s : Step A Q) (m h b : List A) (n : Nat)
    (a : agrees s m h n) : compareAll s m h b n := by
  intro j hj
  have same : agrees s b b n := fun _ _ => rfl
  unfold correct
  rw [same_tally _ _ _ _ (interleave _ _ _ _ _ _ a same) _ hj,
    same_tally _ _ _ _ (interleave _ _ _ _ _ _ same a) _ (show depth (reverseVerdict j) ≤ n by rw [reverse_depth]; exact hj)]

def onX (u : List (Q × Bool)) : PathQ Q := u.map (fun x => ((false,x.1),x.2))
theorem projection (s : Step A Q) (u : List (Q × Bool)) (w : List (A × A)) :
    traceCount (pair s) (onX u) w = traceCount s u (w.map Prod.fst) := by
  have step (q : Q) (b : Bool) (xs : List (A × A)) :
      (branch (pair s) (false,q) b xs).map Prod.fst =
      branch s q b (xs.map Prod.fst) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨x,y⟩
      by_cases eq : (s x q).1 = b <;> simp [branch,pair,ih,eq]
  induction u generalizing w with
  | nil => simp [onX,traceCount]
  | cons a u ih =>
    unfold onX at *
    simp [traceCount,ih,step]

theorem smaller (s : Step A Q) (x y u v : List (A × A)) (n : Nat)
    (sameB : agrees s (y.map Prod.fst) (v.map Prod.fst) n)
    (tie : ∀ t, t.length ≤ n →
      correct (pair s) x y (detector (onX t)) =
      correct (pair s) u v (detector (onX t))) :
    agrees s (x.map Prod.fst) (u.map Prod.fst) n := by
  intro t h
  have len : y.length = v.length := by simpa [traceCount] using sameB [] (Nat.zero_le _)
  have eq := tie t h
  have l := complement (pair s) (detector (onX t)) y
  have r := complement (pair s) (detector (onX t)) v
  have k (w : List (A × A)) :
      countX (pair s) (detector (onX t)) w = traceCount s t (w.map Prod.fst) :=
    (detects _ _ _).2.trans (projection _ _ _)
  unfold correct at eq
  simp only [k] at l r eq
  have fixed := sameB t h
  omega

theorem swap_safe (s : Step A Q) (x : List (A × A)) (n : Nat)
    (h : (x.map Prod.swap).Perm x) :
    noAdvantage (pair s) x (x.map Prod.swap) n := by
  have perm (t : PathQ Q) (a b : List (A × A)) (e : a.Perm b) :
      traceCount (pair s) t a = traceCount (pair s) t b := by
    induction t generalizing a b with
    | nil => exact e.length_eq
    | cons p t ih =>
      rcases p with ⟨q,r⟩
      apply ih
      clear ih
      induction e with
      | nil => exact .nil
      | cons c _ hi =>
        simp only [branch]
        split
        · exact .cons _ hi
        exact hi
      | swap a b l =>
        simp only [branch]
        split <;> split <;> first | exact .swap _ _ _ | exact .refl _
      | trans _ _ i j => exact i.trans j
  exact (interrogation_criterion _ _ _ h.length_eq.symm _).mpr (fun t _ => perm t _ _ h.symm)

theorem binary (x : List (Bool × Bool))
    (marginal : (x.map Prod.fst).count true = (x.map Prod.snd).count true) :
    (x.map Prod.swap).Perm x := by
  have bal (w : List (Bool × Bool)) :
      (w.map Prod.fst).count true + w.count (false,true) =
      (w.map Prod.snd).count true + w.count (true,false) := by
    induction w with
    | nil => rfl
    | cons p w ih =>
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> simp <;> omega
  have z := bal x
  have sw (w : List (Bool × Bool)) (p : Bool × Bool) :
      (w.map Prod.swap).count p = w.count p.swap := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rcases a with ⟨a,b⟩
      rcases p with ⟨c,d⟩
      simp [List.count_cons,ih,Prod.swap,and_comm]
  apply List.perm_iff_count.mpr
  rintro ⟨a,b⟩
  rw [sw]
  cases a <;> cases b <;> simp [Prod.swap] <;> omega

abbrev Player := Bool × Bool
def speak : Step Player Bool := fun x q => (if q then x.2 else x.1,x)
def aa : Player := (false,false)
def bb : Player := (false,true)
def cc : Player := (true,false)
def cycle3 := [(aa,bb),(bb,cc),(cc,aa)]
def classify (left right : Judge (Bool × Bool)) : Judge (Bool × Bool) :=
  .ask (false,false) (.ask (false,true) left right) (.ask (true,false)
    (.ask (true,true) (.guess true) (.guess false)) (.guess false))
def oriented := classify (.ask (true,true) (.guess false) (.guess true))
    (.ask (true,false) (.guess false) (.guess true))

theorem cyclic :
    (cycle3.map Prod.fst).Perm (cycle3.map Prod.snd) ∧
    depth oriented = 3 ∧ correct (pair speak) cycle3 (cycle3.map Prod.swap) oriented = 6 ∧
    ¬noAdvantage (pair speak) cycle3 (cycle3.map Prod.swap) 3 := by
  refine ⟨?_,rfl,rfl,fun h => (by decide : ¬6 ≤ 3) (h oriented (by decide))⟩
  exact List.Perm.trans (List.Perm.swap _ _ _) (.cons _ (.swap _ _ _))

def population := [aa,bb,cc]
def weak : Judge (Bool × Bool) := .ask (false,false) (.guess true) (.guess false)
def sharp : Judge (Bool × Bool) :=
  .ask (false,false) (.ask (true,false)
    (.ask (false,true) (.guess false) (.guess true)) (.guess true)) (.guess false)
def second : Judge (Bool × Bool) := .ask (false,true) (.guess false) (.guess true)
def score (a b : Player) := correct (pair speak) [(a,b)] [(b,a)]

theorem redesign :
    compareAll speak population population [cc] 3 ∧
    noAdvantage (pair speak) (cross population population) (cross population population) 3 ∧
    (cycle3.map Prod.fst = population) ∧
    (cycle3.map Prod.snd).Perm population ∧
    ¬noAdvantage (pair speak) cycle3 (cycle3.map Prod.swap) 3 ∧
    noAdvantage (pair speak) [(aa,aa),(bb,bb),(cc,cc)]
      [(aa,aa),(bb,bb),(cc,cc)] 3 := by
  have tie : compareAll speak population population [cc] 3 := fun _ _ => rfl
  exact ⟨tie,direct _ _ _ _ _ rfl (by decide) tie,rfl,cyclic.1.symm,
    cyclic.2.2.2,swap_safe speak [(aa,aa),(bb,bb),(cc,cc)] 3 (.refl _)⟩

theorem role_change :
    compareAll speak [bb] [bb] [cc] 3 ∧ score bb bb sharp = 1 ∧
    score bb aa sharp = 2 ∧
    ¬compareAll speak [bb] [aa] [cc] 3 := by
  refine ⟨fun _ _ => rfl,rfl,rfl,?_⟩
  intro p
  exact (by decide : (2 : Nat) ≠ 1) (p second (by decide))

def panel (j : List (Judge (Bool × Bool))) (a b : Player) :=
  (j.map (score a b)).sum
def modest := [weak,weak,weak,sharp,sharp]
def expert := [weak,weak,sharp,sharp,sharp]

theorem common_judges :
    (∀ j, j ∈ modest ∨ j ∈ expert → score bb cc j = 2 ∧ score aa cc j = 2) ∧
    panel modest bb aa = 7 ∧ panel expert bb aa = 8 ∧
    score bb aa weak = 1 ∧ score bb aa sharp = 2 ∧
    depth sharp = 3 ∧ depth weak = 1 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro j hj
  simp [modest,expert] at hj
  have z : j = weak ∨ j = sharp := hj
  rcases z with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem limited_panel (s : Step A Q) (x y u v : List (A × A)) (n : Nat)
    (sameB : agrees s (y.map Prod.fst) (v.map Prod.fst) n)
    (tie : ∀ t, t.length ≤ n →
      correct (pair s) x y (detector (onX t)) =
      correct (pair s) u v (detector (onX t))) :
    noAdvantage (pair s)
      (cross (x.map Prod.fst) (u.map Prod.fst))
      (cross (u.map Prod.fst) (x.map Prod.fst)) n := by
  have a := smaller _ _ _ _ _ _ sameB tie
  exact (interrogation_criterion _ _ _ (by rw [size,size,Nat.mul_comm]) _).mpr
    (interleave _ _ _ _ _ _ a (fun t h => (a t h).symm))

theorem changed_reference :
    (∀ j, score bb bb j = score aa aa j) ∧ score bb aa sharp = 2 ∧
    ¬agrees speak [bb] [aa] 1 := by
  refine ⟨?_,rfl,?_⟩
  · intro j
    have p (a : Player) : score a a j = 1 := complement _ j [(a,a)]
    rw [p,p]
  intro a
  exact (by decide : (1 : Nat) ≠ 0) (a [(true,true)] (by decide))

end Exchange

end Philosophy.Arguments.ImitationGame
end
