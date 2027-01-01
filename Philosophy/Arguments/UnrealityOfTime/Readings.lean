module

public import Philosophy.Arguments.UnrealityOfTime.Reconstruction

/-!
# McTaggart — The unreality of time

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.UnrealityOfTime

/-!
## Alternative premises

Does a coherent tense table single out now?
-/

namespace Alternatives
open Reconstruction Reconstruction.Tense
def preserves (f : Int → Int) := ∀ e t, series (f e) (f t) = series e t
def invariant (P : Int → Prop) :=
  ∀ f : Int → Int, Function.Surjective f → preserves f → ∀ t, P (f t) ↔ P t

theorem shift (k : Int) :
    Function.Surjective (fun t : Int => t+k) ∧ preserves (fun t => t+k) := by
  refine ⟨fun y => ⟨y-k, by simp⟩, ?_⟩
  intro e t
  simp [series]

theorem no_privilege (P : Int → Prop) (h : invariant P) :
    ∀ t u, P t → P u := by
  intro t u ht
  obtain ⟨onto, keep⟩ := shift (u-t)
  have hu := (h _ onto keep t).mpr ht
  simpa only [show t + (u-t) = u by omega] using hu

theorem unique_impossible (P : Int → Prop) (h : invariant P) :
    ¬ ∃ t, P t ∧ ∀ u, P u → u = t := by
  rintro ⟨t, ht, unique⟩
  have bad := unique (t+1) (no_privilege P h t _ ht)
  omega

theorem anchored (a : Int) :
    (∀ t, series t a = present ↔ t = a) ∧
    (∀ f : Int → Int, preserves f → f a = a →
      ∀ t, series (f t) a = present ↔ series t a = present) ∧
    ¬invariant (fun t => series t a = present) := by
  refine ⟨fun t => present_unique t a, ?_, ?_⟩
  · intro f keep fixed t
    have H := keep t a
    rw [fixed] at H
    rw [H]
  · intro h
    exact unique_impossible _ h ⟨a, (present_unique a a).mpr rfl,
      fun t => (present_unique t a).mp⟩
def covariant (pick : Int → Int) := ∀ t k, pick (t+k) = pick t+k

theorem wrong_clock :
    covariant (fun t => t+1) ∧ ∀ t, series (t+1) t = future := by
  constructor
  · intro t k
    change t + k + 1 = t + 1 + k
    omega
  · intro t
    unfold series
    grind

theorem calibration (pick : Int → Int) (cov : covariant pick) (a : Int) :
    series (pick a) a = present ↔ ∀ t, series (pick t) t = present := by
  refine ⟨?_, fun h => h a⟩
  intro h t
  have fixed := (present_unique _ _).mp h
  have move := cov a (t-a)
  rw [show a + (t-a) = t by omega, fixed] at move
  apply (present_unique _ _).mpr
  omega
end Alternatives

/-!
## Boundary case

Can an incorrect clock still stop the formal regress?
-/

namespace Boundary
open Reconstruction

def account (c : Int → Int) : Account Bool Int where
  view l := if l then fun e t => series e (c t) else series
  higher a b := a = false ∧ b = true
  basic a := a = true

theorem decoding (c : Int → Int) :
    explains (account c) 1 false ↔ Function.Injective c := by
  rw [stopping_rule _ _ _ real_variation]
  constructor
  · rintro (h | ⟨h,⟨⟨_,eq⟩,r⟩,_⟩)
    · cases h
    subst h
    have inj := (no_merger present_unique _).mp r
    intro a b same
    apply inj
    funext e
    exact congrArg (series e) same
  · intro inj
    refine .inr ⟨true, ⟨⟨rfl,rfl⟩, (no_merger present_unique _).mpr ?_⟩, rfl⟩
    intro a b eq
    apply inj
    have h : series (c a) (c a) = series (c a) (c b) := congrFun eq (c a)
    exact (present_unique _ _).mp (h.symm.trans ((present_unique _ _).mpr rfl))

theorem direction :
    explains (account (fun t => -t)) 1 false ∧
    ¬ explains (account (fun _ => 0)) 1 false ∧
    series 0 1 = Tense.past ∧ series 0 (-1) = Tense.future := by
  exact ⟨(decoding (fun t => -t)).mpr (fun a b h => by change -a = -b at h; omega),
    fun h => by have inj := (decoding _).mp h; exact (by decide : (0:Int) ≠ 1) (@inj 0 1 rfl),
    by decide, by decide⟩

def skew (t : Int) := if t = 1 then 1 else 2*t

theorem skew_test :
    (∀ a b, a < b → skew a < skew b) ∧
    skew 0 = 0 ∧ skew 2 = 4 ∧ explains (account skew) 1 false ∧
    series 2 (skew 1) = Tense.future ∧ series 1 1 = Tense.present := by
  have up : ∀ a b, a < b → skew a < skew b := by
    intro a b h
    unfold skew
    split <;> split <;> omega
  refine ⟨up, by decide, by decide, (decoding _).mpr ?_, by decide, by decide⟩
  intro a b eq
  unfold skew at eq
  split at eq <;> split at eq <;> omega

theorem middle (c : Int → Int) (start : c 0 = 0) (stop : c 2 = 4) :
    series 2 (c 1) = Tense.present ↔ c 1 - c 0 = c 2 - c 1 := by
  rw [present_unique]
  omega

theorem no_primitive (c : Int → Int) :
    ¬ ∃ n, explains {account c with basic := fun _ => False} n false :=
  regress _ (fun _ h => h) _ real_variation

theorem calibrated :
    explains (account (fun i => 2*i)) 1 false ∧
    ∀ e t : Int, series (2*e) (2*t) = series e t := by
  refine ⟨(decoding (fun i => 2*i)).mpr ?_, ?_⟩
  · intro a b h; change 2*a = 2*b at h; omega
  · intro e t
    unfold series
    simp only [show (2*e < 2*t) = (e < t) by apply propext; omega, show (2*e = 2*t) = (e = t) by apply propext; omega]
end Boundary

/-!
## Related arguments

Does distinguishing dates answer the regress if the direction of time itself is in question?
-/

namespace Exchange

open Reconstruction Tense

-- C gives betweenness. A proposed ranking must respect it.
def inside (x y z : Int) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)
def along (f : Int → Int) := ∀ x y z, x < y → y < z → inside (f x) (f y) (f z)

theorem anchor {f : Int → Int} (h : along f) (pos : f 0 < f 1) :
    ∀ x y, x < y → f x < f y := by
  intro x y xy
  let z := max y 1 + 1
  have yz : y < z := by unfold z; omega
  have oz : 1 < z := by unfold z; omega
  have a := h 0 1 z (by decide) oz
  have b := h x y z xy yz
  unfold inside at a b
  rcases Int.lt_trichotomy x 0 with t|t|t
  · have c := h x 0 z t (by omega)
    unfold inside at c
    omega
  · subst x; omega
  have c := h 0 x z t (by omega)
  unfold inside at c
  omega

theorem alternatives {f : Int → Int} (h : along f) :
    (∀ x y, x < y → f x < f y) ∨ (∀ x y, x < y → f y < f x) := by
  by_cases pos : f 0 < f 1
  · exact .inl (anchor h pos)
  right
  have n : along (fun x => - f x) := by
    intro x y z a b
    have u := h x y z a b
    simp only [inside] at u ⊢
    omega
  have k := h 0 1 2 (by decide) (by decide)
  unfold inside at k
  have ab : -f 0 < -f 1 := by omega
  intro x y xy
  exact Int.lt_of_neg_lt_neg (anchor n ab x y xy)

def rank (d : Bool) (x : Int) := if d then x else -x
def asOf (d : Bool) (e t : Int) := series (rank d e) (rank d t)

theorem reversed :
    (∀ d, along (rank d) ∧ (∀ e t, asOf d e t = present ↔ e = t) ∧ changes (asOf d)) ∧
    asOf true 1 0 = future ∧ asOf false 1 0 = past := by
  refine ⟨fun d => ⟨?_,?_,⟨0,0,1,?_⟩⟩,rfl,rfl⟩
  · intro x y z xy yz
    cases d <;> simp [rank,inside] <;> omega
  · intro e t
    unfold asOf
    rw [present_unique]
    cases d <;> simp [rank]
  cases d <;> decide

-- Local result for the indexed speaker, regardless of chosen direction.
theorem indexed (d : Bool) :
    (∀ e, ∃ u v, rank d u < rank d e ∧ rank d e < rank d v ∧
      asOf d e u = future ∧ asOf d e e = present ∧ asOf d e v = past) ∧
    sharedWitness (asOf d) id := by
  refine ⟨?_, (shared_criterion ..).mpr ⟨asOf d,fun _ _ => rfl⟩⟩
  intro e
  have inv (x : Int) : rank d (rank d x) = x := by cases d <;> simp [rank]
  obtain ⟨⟨u,hu,hf⟩,hp,⟨v,hv,hl⟩,_⟩ := successive (rank d e)
  refine ⟨rank d u, rank d v, ?_⟩
  simp only [asOf,inv]
  exact ⟨hu,hv,hf,hp,hl⟩

-- Half-line. Every event and the only endpoint keep their names.
def edge (d : Bool) (e t : Nat) := asOf d e t
def earlier (d : Bool) (x y : Nat) := rank d x < rank d y
def onceAhead (d : Bool) (e : Nat) :=
  ∃ u, earlier d u e ∧ edge d e u = future
def laterPast (d : Bool) (e : Nat) :=
  ∃ u, earlier d e u ∧ edge d e u = past

theorem fixed_end (d : Bool) :
    (∀ x y z : Nat, inside (rank d x) (rank d y) (rank d z) ↔ inside x y z) ∧
    (∀ y z : Nat, ¬ inside y 0 z) ∧
    (∀ x : Nat, (∀ y z : Nat, ¬ inside y x z) → x = 0) ∧
    (∀ e t, edge d e t = present ↔ e = t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y z
    cases d <;> simp [rank,inside] <;> omega
  · intro y z
    unfold inside
    omega
  · intro x hx
    have h := hx 0 (x+1)
    unfold inside at h
    omega
  intro e t
  simp [edge,(reversed.1 d).2.1]; omega

theorem brink (d : Bool) :
    (onceAhead d 0 ↔ d = false) ∧ (laterPast d 0 ↔ d = true) ∧
    (∀ e, 0 < e → onceAhead d e ∧ laterPast d e) := by
  have fut (x y : Nat) (h : earlier d x y) : edge d y x = future := by
    unfold earlier at h
    unfold edge asOf series
    split <;> first | omega | split <;> first | rfl | omega
  have pst (x y : Nat) (h : earlier d x y) : edge d x y = past := by
    simp [edge,asOf,series,show rank d x < rank d y from h]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨u,hu,_⟩
    cases d <;> simp [earlier,rank] at hu ⊢ <;> omega
  · intro hd
    subst d
    exact ⟨1,by unfold earlier; decide,by decide⟩
  · rintro ⟨u,hu,_⟩
    cases d <;> simp [earlier,rank] at hu ⊢ <;> omega
  · intro hd
    subst d
    exact ⟨1,by unfold earlier; decide,by decide⟩
  intro e pos
  have left : ∃ u, earlier d u e := by
    cases d
    · exact ⟨e+1,by simp [earlier,rank]; omega⟩
    exact ⟨0,by simp [earlier,rank]; omega⟩
  have right : ∃ u, earlier d e u := by
    cases d
    · exact ⟨0,by simp [earlier,rank]; omega⟩
    exact ⟨e+1,by simp [earlier,rank]; omega⟩
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  exact ⟨⟨u,hu,fut _ _ hu⟩,⟨v,hv,pst _ _ hv⟩⟩

-- Lower and proposed higher profiles are compared across possible orientations.
-- The extra Bool on event names is ignored throughout.
abbrev Setting := Bool × Nat
def table (signal : Bool → Bool) (e t : Setting) :=
  edge (signal t.1) e.2 t.2

theorem distinguish (s t : Setting) :
    profile (table id) s = profile (table id) t ↔ s = t := by
  constructor
  · intro h
    have eq := congrFun h (true,s.2)
    have n : s.2 = t.2 := ((fixed_end t.1).2.2.2 s.2 t.2).mp
      (eq.symm.trans (((fixed_end s.1).2.2.2 s.2 s.2).mpr rfl))
    have next := congrFun h (true,s.2+1)
    simp only [profile,table,id,n,edge,asOf,series,rank] at next
    refine Prod.ext ?_ n
    cases hs : s.1 <;> cases ht : t.1 <;> first | rfl | simp [hs,ht] at next
    all_goals repeat' split at next
    all_goals first | contradiction | omega
  rintro rfl
  rfl

theorem code (s : Bool → Bool) :
    represents (table id) (profile (table s)) ↔ s false ≠ s true := by
  rw [index_criterion]
  have key (x : Setting) : profile (table s) x = profile (table id) (s x.1,x.2) := rfl
  constructor
  · intro h eq
    have clash := (distinguish ..).mp (h (false,0) (true,0) (by rw [key,key]; simp [eq]))
    cases clash
  intro different x y same
  rw [key,key,distinguish] at same
  have hs : s x.1 = s y.1 := congrArg Prod.fst same
  apply (distinguish ..).mpr
  have hn := congrArg Prod.snd same
  refine Prod.ext ?_ hn
  cases hx : x.1 <;> cases hy : y.1 <;> first | rfl | simp [hx,hy] at hs
  · exact (different hs).elim
  exact (different hs.symm).elim

def trial (signal : Bool → Bool) (admitTop : Prop) : Account Bool Setting where
  view l := if l then table signal else table id
  higher l k := l = false ∧ k = true
  basic l := l = true ∧ admitTop

theorem stop (s : Bool → Bool) (p : Prop) :
    (∃ n, explains (trial s p) n false) ↔ p ∧ s false ≠ s true := by
  have v : changes ((trial s p).view false) := ⟨(true,0),(true,0),(true,1),by exact (by decide : present ≠ past)⟩
  have reach : ∀ n l, reaches (trial s p) n l → p := by
    intro n
    induction n with
    | zero => exact fun _ h => h.2
    | succ n ih =>
      rintro _ (h|⟨k,_,h⟩)
      · exact h.2
      exact ih k h
  constructor
  · rintro ⟨n,h⟩
    have step := (stopping_rule _ _ _ v).mp h
    refine ⟨reach n false step, (code s).mp ?_⟩
    cases n with
    | zero => cases step.1
    | succ n =>
      rcases step with bad | ⟨k,edge',_⟩
      · cases bad.1
      have hk : k = true := edge'.1.2
      subst k
      exact edge'.2
  rintro ⟨hp,diff⟩
  exact ⟨1,(stopping_rule _ _ _ v).mpr
    (.inr ⟨true,⟨⟨rfl,rfl⟩,(code s).mpr diff⟩,rfl,hp⟩)⟩

theorem orientation :
    (∀ d, represents (edge d) id) ∧
    (¬ ∃ n, explains (trial (fun _ => true) True) n false) ∧
    (∃ n, explains (trial id True) n false) ∧
    (¬ ∃ n, explains (trial id False) n false) := by
  refine ⟨fun d => ⟨edge d,fun _ _ => rfl⟩,?_,?_,?_⟩ <;> simp [stop]

-- A fixed origin of presentness, with events passing in the opposite direction.
def offset (d : Bool) (x t : Nat) := rank d x - rank d t

theorem stationary (d : Bool) (x y t : Nat) :
    series (offset d x t) 0 = edge d x t ∧
    (offset d x t < offset d y t ↔ earlier d x y) ∧
    (offset d t y < offset d t x ↔ earlier d x y) := by
  unfold edge asOf earlier offset series
  refine ⟨?_,by omega,by omega⟩
  repeat' split
  all_goals first | rfl | omega

-- Reporting that zero was once future encodes an orientation.
def reports (s : Bool → Bool) := ∀ d, s d = true ↔ onceAhead d 0

theorem borrowed :
    reports (!·) ∧
    ∀ s, reports s → ((∃ n, explains (trial s True) n false) ∧
      ∀ d x y, earlier d x y ↔ if s d then y < x else x < y) := by
  constructor
  · intro d
    rw [(brink d).1]
    cases d <;> decide
  intro s h
  have a := (h false).mpr ((brink false).1.mpr rfl)
  have b : s true ≠ true := fun k => (by decide : true ≠ false) ((brink true).1.mp ((h true).mp k))
  have c := Bool.eq_false_iff.mpr b
  refine ⟨(stop s True).mpr ⟨trivial,by rw [a,c]; decide⟩,?_⟩
  intro d x y
  cases d <;> simp [a,c,earlier,rank] <;> omega

end Exchange

end Philosophy.Arguments.UnrealityOfTime
end
