module

public import Philosophy.Arguments.Death.Reconstruction

/-!
# Epicurus — Why death is nothing to us

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Death

/-!
## Alternative premises

When does possible deprivation survive every nonempty narrowing of the available futures?
-/

namespace Alternatives
open Reconstruction
abbrev Menu := List Int → Prop
def possible (l : Life) (m : Menu) := ∃ t, m t ∧ Loss total l (extend l t)
def stable (l : Life) (m : Menu) :=
  possible l m ∧ ∀ n : Menu, (∀ t, n t → m t) → (∃ t, n t) → possible l n

theorem stable_iff (l : Life) (m : Menu) :
    stable l m ↔ (∃ t, m t) ∧ ∀ t, m t → 0 < t.sum := by
  constructor
  · rintro ⟨⟨t,ht,_⟩,all⟩
    refine ⟨⟨t,ht⟩,fun u hu => ?_⟩
    obtain ⟨v,rfl,h⟩ := all (fun x => u = x) (fun _ e => e ▸ hu) ⟨u,rfl⟩
    exact (loss_iff _ _).mp h
  · rintro ⟨⟨t,ht⟩,pos⟩
    refine ⟨⟨t,ht,(loss_iff _ _).mpr (pos t ht)⟩,?_⟩
    rintro n sub ⟨u,hu⟩
    exact ⟨u,hu,(loss_iff _ _).mpr (pos u (sub _ hu))⟩

def mixed : Menu := fun t => t = [1] ∨ t = [-1]
def injured : Menu := fun t => t = [-1]

theorem narrowing (l : Life) :
    possible l mixed ∧ ¬ stable l mixed ∧ (∃ t, injured t) ∧
    (∀ t, injured t → mixed t) ∧ ¬ possible l injured := by
  refine ⟨⟨[1],Or.inl rfl,(loss_iff _ _).mpr (by decide)⟩,
    fun h => ?_,⟨[-1],rfl⟩,fun _ h => Or.inr h,?_⟩
  · exact (by decide : ¬ (0 : Int) < ([-1] : List Int).sum)
      (((stable_iff _ _).mp h).2 [-1] (Or.inr rfl))
  · rintro ⟨t,ht,h⟩
    change t = [-1] at ht
    subst t
    exact (by decide : ¬ (0 : Int) < ([-1] : List Int).sum) ((loss_iff _ _).mp h)

theorem positive_only (l : Life) :
    stable l (fun t => t = [1]) ∧ (∀ t, ¬ WorseAt l (extend l [1]) t) :=
  ⟨(stable_iff _ _).mpr ⟨⟨[1],rfl⟩,by rintro _ rfl; decide⟩,fun t => (no_date l [1] t).1⟩
end Alternatives

/-!
## Boundary case

Does an earlier possible beginning stand to a person as a later possible death does?
-/

namespace Boundary
open Reconstruction

structure Dated where
  start : Nat
  life : Life

def atDate (z : Dated) (d : Nat) :=
  if z.start ≤ d then experience z.life (d-z.start) else none
def now (l : Life) : Dated := ⟨1,l⟩
def early (l : Life) (x : Int) : Dated := ⟨0,⟨x,scores l⟩⟩
def late (l : Life) (x : Int) : Dated := ⟨1,extend l [x]⟩
def admits (rel : Dated → Dated → Prop) (z w : Dated) :=
  rel z w ∧ Loss total z.life w.life

theorem same_dates (l : Life) (x : Int) (d : Nat) (a : Int)
    (e : atDate (now l) d = some a) :
    atDate (early l x) d = some a ∧ atDate (late l x) d = some a := by
  cases d with
  | zero => simp [now,atDate] at e
  | succ t =>
    have f : experience l t = some a := by simpa [now,atDate] using e
    constructor
    · simpa [early,atDate,experience,scores] using f
    · simpa [late,atDate] using ((shared l [x] t ⟨a,f⟩).trans f)

theorem symmetry (l : Life) (x : Int) :
    total (early l x).life = total (late l x).life ∧
    (Loss total l (early l x).life ↔ 0 < x) := by
  simp [total,early,late,extend,scores,Loss]
  omega

theorem boundary (l : Life) (x : Int) (pos : 0 < x) (rel : Dated → Dated → Prop) :
    (admits rel (now l) (late l x) ∧ ¬admits rel (now l) (early l x)) ↔
    rel (now l) (late l x) ∧ ¬rel (now l) (early l x) := by
  have h := (symmetry l x).2.mpr pos
  have k := (loss_iff l [x]).mpr (by simpa using pos)
  change (_ ∧ Loss total l (extend l [x])) ∧ ¬(_ ∧ Loss total l (early l x).life) ↔ _
  simp [h,k]

def fixOnset (z w : Dated) := z.start = w.start

-- A proposed origin at c must precede or coincide with both onsets.
def retain (c : Nat) (z w : Dated) := c ≤ z.start ∧ c ≤ w.start

theorem origin (l : Life) (x : Int) (pos : 0 < x) (c : Nat) (valid : c ≤ 1) :
    admits (retain c) (now l) (late l x) ∧
    (admits (retain c) (now l) (early l x) ↔ c = 0) ∧
    admits fixOnset (now l) (late l x) ∧
    ¬admits fixOnset (now l) (early l x) := by
  have past := (symmetry l x).2.mpr pos
  have future : Loss total l (late l x).life :=
    (loss_iff l [x]).mpr (by simpa using pos)
  refine ⟨⟨⟨valid,valid⟩,future⟩,?_,⟨rfl,future⟩,fun h => Nat.noConfusion (show 1 = 0 from h.1)⟩
  exact ⟨fun h => Nat.eq_zero_of_le_zero h.1.2,fun e =>
    ⟨⟨valid,by change c ≤ 0; omega⟩,past⟩⟩

theorem return_to_death (l : Life) (x : Int) (pos : 0 < x) :
    (∀ r m, Experiential r m → Forward r → ¬m l (dead l)) ∧
    admits (retain 0) (now l) (late l x) ∧
    admits (retain 0) (now l) (early l x) ∧
    (∀ t, ¬WorseAt l (extend l [x]) t) := by
  have d := deprivation l [x] (by simpa using pos)
  have yes := origin l x pos 0 (by decide)
  exact ⟨d.1,yes.1,yes.2.1.mpr rfl,d.2.2⟩

theorem controls (l : Life) :
    ¬admits (retain 0) (now l) (early l 0) ∧
    ¬admits (retain 0) (now l) (late l (-1)) ∧
    atDate (now l) 0 = none ∧ atDate (early l 1) 0 = some 1 := by
  exact ⟨fun h => (by decide : ¬ (0 : Int) < 0) ((symmetry l 0).2.mp h.2),
    fun h => (by decide : ¬ (0 : Int) < ([-1] : List Int).sum) ((loss_iff l [-1]).mp h.2),rfl,rfl⟩

def base (l : Life) : Dated := ⟨2,l⟩
def sooner (l : Life) : Dated := ⟨1,⟨2,scores l⟩⟩
def before (l : Life) : Dated := ⟨0,⟨1,1::scores l⟩⟩

theorem margin (l : Life) :
    total (sooner l).life = total (before l).life ∧
    admits (retain 1) (base l) (sooner l) ∧
    ¬admits (retain 1) (base l) (before l) ∧
    ¬admits fixOnset (base l) (sooner l) ∧
    (∀ t, atDate (base l) (t+2) = atDate (sooner l) (t+2) ∧
      atDate (base l) (t+2) = atDate (before l) (t+2)) := by
  refine ⟨?_,⟨⟨by simp [base],by simp [sooner]⟩,(symmetry l 2).2.mpr (by decide)⟩,
    fun h => (by decide : ¬1 ≤ (0:Nat)) h.1.2,
    fun h => (by decide : (2:Nat) ≠ 1) h.1,?_⟩
  · simp [total,sooner,before,scores]
    omega
  · intro t
    simp [atDate,base,sooner,before,experience,scores]

def felt (r : Link) (l : Life) (e : Condition) :=
  ∃ d t a, e d ∧ r d t ∧ atDate (now l) t = some a

theorem temporal (l : Life) :
    Forward (fun d t => d ≤ t) ∧
    felt (fun d t => d ≤ t) l (fun d => d = 0) ∧
    ¬felt Eq l (fun d => d = 0) ∧
    (∀ m, Experiential (fun d t => d ≤ t) m → ¬m l (dead l)) := by
  refine ⟨fun _ _ h => h,⟨0,1,l.first,rfl,by decide,rfl⟩,?_,
    fun m h => epicurus _ m h (fun _ _ k => k) l⟩
  rintro ⟨_,_,a,rfl,rfl,h⟩
  simp [atDate,now] at h

end Boundary

/-!
## Related arguments

Can the Epicurean limit of pleasure block a comparison with a longer life even when no harm is
felt?
-/

namespace Exchange

open Reconstruction

-- 1 labels a settled interval, 0 an unsettled but painless interval.
def settled (k : Nat) (xs : List Int) :=
  ∃ p q, xs = p ++ List.replicate k 1 ++ q

def finished (k : Nat) : Life → Prop := fun l => settled k (scores l)
def noGain (v : Ranking) (l : Life) := ∀ t, ¬ Loss v l (extend l t)

theorem kept {k : Nat} {l : Life} (h : finished k l) (t : List Int) :
    finished k (extend l t) := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨p,q ++ t,?_⟩
  change scores l ++ t = _
  rw [h,List.append_assoc]

theorem attainable (k : Nat) (l : Life) :
    finished k (extend l (List.replicate k 1)) :=
  ⟨scores l,[], by rw [List.append_nil]; rfl⟩

noncomputable def prize (complete : Life → Prop) (l : Life) : Int := by
  classical
  exact if complete l then 1 else 0

theorem loss_test (C : Life → Prop) (l k : Life) :
    Loss (prize C) l k ↔ ¬ C l ∧ C k := by
  classical
  by_cases h : C l <;> by_cases e : C k <;> simp [Loss,prize,h,e]

theorem completion (k : Nat) (l : Life) :
    noGain (prize (finished k)) l ↔ finished k l := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact h _ ((loss_test ..).mpr ⟨bad,attainable k l⟩)
  intro h t loss
  exact ((loss_test ..).mp loss).1 h

theorem additive (l : Life) :
    Loss total l (extend l [1]) ∧ ¬ noGain total l ∧
    ∀ r p, Experiential r p → Forward r → ¬ p l (dead l) := by
  have h := deprivation l [1] (by decide)
  exact ⟨h.2.1,fun k => k _ h.2.1,h.1⟩

theorem premature (k : Nat) (hk : 0 < k) :
    ¬ finished k (brief 0) ∧ ¬ LocalShortening (prize (finished k)) := by
  have bad : ¬ finished k (brief 0) := by
    rintro ⟨p,q,h⟩
    have one : (1 : Int) ∈ scores (brief 0) := by
      rw [h]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp; omega))
    simp [scores,brief] at one
  exact ⟨bad,fun h => bad ((completion k _).mp
    (fun t => Int.not_lt.mpr ((shortening_iff _).mp h _ t)))⟩

theorem two_readings :
    noGain (prize (finished 1)) (brief 1) ∧
    Loss (prize (finished 2)) (brief 1) (extend (brief 1) [1]) ∧
    ¬ Pain Eq (brief 1) (dead (brief 1)) ∧
    ∀ t, ¬ WorseAt (brief 1) (extend (brief 1) [1]) t := by
  refine ⟨(completion ..).mpr ⟨[],[],rfl⟩,
    (loss_test ..).mpr ⟨?_,[],[],rfl⟩, (additive _).2.2 _ _ (pain_sensory _) (fun _ _ e => Nat.le_of_eq e),
    fun t => (no_date ..).1⟩
  rintro ⟨p,q,h⟩
  have k := congrArg List.length h
  simp [scores,brief] at k
  omega

def atEnd (k : Nat) (l : Life) :=
  ∃ p, scores l = p ++ List.replicate k 1

def cost : List Int → Int
  | [] => 0
  | x :: xs => max 0 (-x) + cost xs

theorem charges (t : List Int) :
    0 ≤ cost t ∧ ∀ u, cost (t ++ u) = cost t + cost u := by
  induction t with
  | nil => simp [cost]
  | cons a t ih =>
    simp only [cost,List.cons_append,ih.2]
    have := ih.1
    constructor
    · omega
    intro u
    omega

theorem painless (k : Nat) : cost (List.replicate k 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,cost,ih]; decide

noncomputable def net (k : Nat) (l : Life) := 2 * prize (finished k) l - cost (scores l)

theorem reaches (k : Nat) (l : Life) (t : List Int) :
    Loss (net k) l (extend l t) ↔ ¬ finished k l ∧ finished k (extend l t) ∧ cost t < 2 := by
  classical
  have cut : cost (scores (extend l t)) = cost (scores l) + cost t :=
    (charges (scores l)).2 t
  have := (charges t).1
  unfold Loss net
  rw [cut]
  by_cases h : finished k l <;> by_cases j : finished k (extend l t) <;>
    simp [prize,h,j] <;> omega

theorem paid (k : Nat) (l : Life) :
    noGain (net k) l ↔ finished k l := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact h _ ((reaches ..).mpr ⟨bad,attainable k l,by rw [painless]; decide⟩)
  intro h t g
  exact ((reaches ..).mp g).1 h

theorem current (k : Nat) (l : Life) :
    noGain (prize (atEnd k)) l ↔ atEnd k l := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact h (List.replicate k 1) ((loss_test ..).mpr ⟨bad,scores l,rfl⟩)
  intro h t g
  exact ((loss_test ..).mp g).1 h

def good : Life := ⟨1,[1]⟩
def setback := extend good [-1]
def restored := extend setback [1,1]

theorem relapse :
    finished 2 setback ∧ ¬ atEnd 2 setback ∧ atEnd 2 restored ∧
    noGain (prize (finished 2)) setback ∧
    Loss (prize (atEnd 2)) setback restored ∧
    net 2 restored = net 2 setback ∧ net 2 restored < net 2 good := by
  have g : finished 2 good := ⟨[],[],rfl⟩
  have k : finished 2 setback := kept g [-1]
  have t : atEnd 2 restored := ⟨scores setback,rfl⟩
  have n : ¬ atEnd 2 setback := by
    rintro ⟨p,h⟩
    have l := congrArg List.reverse h
    simp [setback,good,extend,scores,List.replicate_succ] at l
  refine ⟨k,n,t,(completion ..).mpr k,(loss_test ..).mpr ⟨n,t⟩,?_⟩
  have z : finished 2 restored := kept k [1,1]
  simp only [net,prize,ite_eq_left z,ite_eq_left k,ite_eq_left g]
  decide

-- A proposed extra ground for concern about dying sooner.
def reason (m : Policy) (v : Ranking) (l : Life) (allow : List Int → Prop) :=
  m l (dead l) ∨ ∃ t, allow t ∧ Loss v l (extend l t)

theorem return_to_fear (k : Nat) (l : Life) (allow : List Int → Prop)
    (r : Link) (p : Policy) (h : Experiential r p) (f : Forward r) :
    reason p (net k) l allow ↔
      ¬ finished k l ∧ ∃ t, allow t ∧ finished k (extend l t) ∧ cost t < 2 := by
  rw [reason,or_iff_right (epicurus r p h f l)]
  constructor
  · rintro ⟨t,a,g⟩
    obtain ⟨n,u,c⟩ := (reaches ..).mp g
    exact ⟨n,t,a,u,c⟩
  rintro ⟨n,t,a,u,c⟩
  exact ⟨t,a,(reaches ..).mpr ⟨n,u,c⟩⟩

theorem limited :
    ¬ finished 2 (brief 0) ∧
    ¬ reason (Pain Eq) (net 2) (brief 0) (fun t => t = [1]) ∧
    reason (Pain Eq) (net 2) (brief 0) (fun t => t = [-1,1,1]) ∧
    ¬ reason (Pain Eq) (net 2) (brief 0) (fun t => t = [-2,1,1]) := by
  have h := (premature 2 (by decide)).1
  have r (a) := return_to_fear 2 (brief 0) a Eq _ (pain_sensory _) (fun _ _ e => Nat.le_of_eq e)
  refine ⟨h,?_,(r _).mpr ⟨h,[-1,1,1],rfl,⟨[0,-1],[],rfl⟩,by decide⟩,?_⟩
  · intro g
    obtain ⟨_,t,rfl,⟨p,q,eq⟩,_⟩ := (r _).mp g
    have len := congrArg List.length eq
    simp [scores,brief,extend] at len
    have pn : p.length = 0 := by omega
    have empty : p = [] := List.eq_nil_of_length_eq_zero pn
    subst p
    simp [scores,brief,extend,List.replicate_succ] at eq
  intro g
  obtain ⟨_,t,rfl,_,v⟩ := (r _).mp g
  exact (by decide : ¬ cost [-2,1,1] < 2) v

theorem ceiling :
    (∀ x ∈ scores (extend good [1]), x ≤ 1) ∧
    Loss total good (extend good [1]) ∧
    ¬ reason (Pain Eq) (net 2) good (fun _ => True) ∧
    reason (Pain Eq) total good (fun _ => True) := by
  have h := (additive good).1
  refine ⟨by simp [scores,good,extend],h,?_,.inr ⟨[1],trivial,h⟩⟩
  intro hit
  have cut := (return_to_fear 2 good _ Eq _ (pain_sensory _) (fun _ _ e => Nat.le_of_eq e)).mp hit
  exact cut.1 ⟨[],[],rfl⟩

theorem interrupted :
    let spaced := extend (brief 1) [0,1]
    total spaced = total good ∧ finished 1 spaced ∧ ¬ finished 2 spaced ∧
      finished 2 good ∧ Loss (net 2) spaced (extend spaced [1]) := by
  intro spaced
  have no : ¬ finished 2 spaced := by
    rintro ⟨p,q,h⟩
    have len := congrArg List.length h
    simp [spaced,scores,brief,extend] at len
    match p with
    | [] => simp [spaced,scores,brief,extend,List.replicate_succ] at h
    | [_] => simp [spaced,scores,brief,extend,List.replicate_succ] at h
    | _::_::_ => simp at len; omega
  exact ⟨rfl,⟨[],[0,1],rfl⟩,no,⟨[],[],rfl⟩,
    (reaches ..).mpr ⟨no,⟨[1,0],[],rfl⟩,by decide⟩⟩

end Exchange

end Philosophy.Arguments.Death
end
