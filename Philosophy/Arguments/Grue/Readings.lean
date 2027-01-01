module

public import Philosophy.Arguments.Grue.Reconstruction

/-!
# Goodman — Grue

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Grue

/-!
## Alternative premises

Does allowing only one hypothesis change force a forecast that eventual learning alone leaves
unsettled?
-/

namespace Alternatives
open Reconstruction

def economical (r : Rule) := ∀ s, classOne s → ∀ i j k : Nat, i ≤ j → j ≤ k →
  r i s = r j s ∨ r j s = r k s
def consistent (r : Rule) := ∀ s, classOne s → ∀ n, OnSample (before n) s (r n s)

theorem green_forced {r : Rule} (causal : Causal r) (learn : Learns r classOne)
    (once : economical r) (i : Nat) : r i green = green := by
  obtain ⟨n, h⟩ := learn green (.inl rfl)
  let t := n+i
  have agree : ∀ j, j ≤ t → r j green = r j (switch t) := by
    intro j hj
    apply causal
    intro k hk
    have lt : k < j := of_decide_eq_true hk
    simp [switch_eq,green,show k < t by omega]
  have atT := (agree t (by omega)).symm.trans (h t (by unfold t; omega))
  have ok : classOne (switch t) := .inr ⟨t,rfl⟩
  obtain ⟨m, hm⟩ := learn _ ok
  have le : i ≤ t := by unfold t; omega
  rcases once _ ok i t (m+t) le (by omega) with eq | eq
  · exact (agree i le).trans (eq.trans atT)
  · rw [atT, hm (m+t) (by omega)] at eq
    have bad := congrFun eq t
    simp [switch_eq,green] at bad

theorem lazy_control (k : Nat) : Learns (delay k) classOne ∧ ¬ economical (delay k) := by
  obtain ⟨c,h,bad⟩ := rival_today k
  refine ⟨h, fun once => bad ?_⟩
  rw [green_forced c h once k]
  simp [persist,green]

theorem switch_forced {r : Rule} (causal : Causal r) (learn : Learns r classOne)
    (once : economical r) (fit : consistent r) (t n : Nat) :
    r n (switch t) = if n ≤ t then green else switch t := by
  split
  · rename_i le
    refine Eq.trans ?_ (green_forced causal learn once n)
    apply causal
    intro i hi
    have lt : i < n := of_decide_eq_true hi
    simp [switch_eq,green,show i < t by omega]
  · rename_i h
    have ok : classOne (switch t) := .inr ⟨t,rfl⟩
    obtain ⟨m, hm⟩ := learn _ ok
    rcases once _ ok 0 n (m+n) (by omega) (by omega) with eq | eq
    · have init := causal 0 green (switch t) (by simp [OnSample,before])
      have greenN := (green_forced causal learn once 0).symm.trans (init.trans eq)
      have bad := fit _ ok n t (decide_eq_true (by omega : t < n))
      rw [← greenN] at bad
      simp [switch_eq,green] at bad
    · exact eq.trans (hm _ (by omega))

theorem attainable : consistent persist ∧ economical persist := by
  have step : ∀ t n, persist n (switch t) = if n ≤ t then green else switch t := by
    intro t n
    funext k
    split <;> simp only [persist,switch_eq,green] <;> grind
  refine ⟨fun s _ n => (fit_history n s).1, ?_⟩
  rintro s (rfl|⟨t,rfl⟩) i j k ij jk
  · left
    funext x
    simp [persist,green]
  · rw [step,step,step]
    by_cases h : j ≤ t
    · exact .inl (by simp [h,Nat.le_trans ij h])
    · exact .inr (by simp [h,show ¬ k ≤ t by omega])

end Alternatives

/-!
## Boundary case

Can a learner treat green and grue symmetrically and still settle on a complete history?
-/

namespace Boundary
open Reconstruction
abbrev Learner := Nat → Stream → Option Stream
def Lift (t : Nat) := Option.map (recode (before t))
def Uses (r : Learner) := ∀ n, SampleOnly (before n) (r n)
def Respects (r : Learner) (cuts : Nat → Prop) :=
  ∀ t, cuts t → ∀ n, Neutral (before t) (Lift t) (r n)
def Settles (r : Learner) (s : Stream) := ∃ n, ∀ k, n ≤ k → r k s = some s
def waitFor (d : Nat) : Learner :=
  fun n s => if n ≤ d then none else some (persist n s)

theorem forced_silence {r : Learner} {cuts : Nat → Prop} (use : Uses r)
    (symm : Respects r cuts) {t n : Nat} (allowed : cuts t) (early : n ≤ t)
    (s : Stream) : r n s = none := by
  have eq : r n s = Lift t (r n s) := by
    refine (use n s (recode (before t) s) ?_).trans (symm t allowed n s)
    intro i hi
    have h : i < n := of_decide_eq_true hi
    exact invisible _ _ _ (decide_eq_true (by omega : i < t))
  cases out : r n s with
  | none => rfl
  | some h =>
    rw [out] at eq
    have bad := Option.some.inj eq
    exact False.elim (((disagree_iff _ _ t).mpr (by simp [before])) (congrFun bad t))

theorem wait_uses (d : Nat) : Uses (waitFor d) := by
  intro n a b h
  simp only [waitFor,causal_persist n _ _ h]

theorem past (t n : Nat) (h : t < n) (s : Stream) :
    persist n (recode (before t) s) = recode (before t) (persist n s) := by
  funext i
  by_cases earlier : i < n
  · simp [persist,earlier,recode]
  simp [persist,earlier,recode,before, show n ≠ 0 by omega,
    show ¬i < t by omega, show ¬ n-1 < t by omega]

theorem wait_neutral {d : Nat} {cuts : Nat → Prop}
    (limit : ∀ t, cuts t → t ≤ d) : Respects (waitFor d) cuts := by
  intro t ht n s
  by_cases e : n ≤ d
  · simp [waitFor,e,Lift]
  have h := limit t ht
  simp [waitFor,e,Lift,past t n (by omega)]

theorem wait_learns (d : Nat) (s : Stream) (eventual : ∃ n, ∀ k, n ≤ k → s k = s n) :
    Settles (waitFor d) s := by
  obtain ⟨n,h⟩ := (persist_iff s).mpr eventual
  exact ⟨n+d+1,fun k hk => by simp [waitFor,show ¬ k ≤ d by omega,h k (by omega)]⟩

theorem bound (cuts : Nat → Prop) :
    (∃ r, Uses r ∧ Respects r cuts ∧ ∀ s, classOne s → Settles r s) ↔
    ∃ d, ∀ t, cuts t → t ≤ d := by
  constructor
  · rintro ⟨r,u,q,h⟩
    obtain ⟨n,ok⟩ := h green (Or.inl rfl)
    refine ⟨n,fun t ht => ?_⟩
    by_cases le : n ≤ t
    · have no := forced_silence u q ht le green
      rw [ok n (Nat.le_refl _)] at no
      contradiction
    omega
  rintro ⟨d,h⟩
  exact ⟨_,wait_uses d,wait_neutral h,fun s hs =>
    wait_learns d s ((persist_iff s).mp (eventual_learning.2.1 s hs))⟩

def Inside (r : Learner) (cuts : Nat → Prop) :=
  ∀ t, cuts t → ∀ n s, classOne s → classOne (recode (before t) s) →
    r n (recode (before t) s) = Lift t (r n s)

theorem only_green (cuts : Nat → Prop) :
    (∃ r, Uses r ∧ Inside r cuts ∧ Settles r green) ↔
    ∃ d, ∀ t, cuts t → t ≤ d := by
  constructor
  · rintro ⟨r,u,q,n,ok⟩
    refine ⟨n,fun t ht => ?_⟩
    by_cases le : n ≤ t
    · have same : OnSample (before n) green (recode (before t) green) := by
        intro i hi
        have h : i < n := of_decide_eq_true hi
        exact invisible _ _ _ (decide_eq_true (by omega : i < t))
      have eq := (u n _ _ same).trans
        (q t ht n green (Or.inl rfl) (Or.inr ⟨t,rfl⟩))
      rw [ok n (Nat.le_refl _)] at eq
      have bad : green = switch t := Option.some.inj eq
      have e := congrFun bad t
      simp [green,switch_eq] at e
    omega
  intro b
  obtain ⟨r,u,q,h⟩ := (bound cuts).mpr b
  exact ⟨r,u,fun t ht n s _ _ => q t ht n s,h green (Or.inl rfl)⟩

theorem recoded_coverage (d t : Nat) (s : Stream) (h : classOne s) :
    Settles (waitFor d) (recode (before t) s) := by
  obtain ⟨n,tail⟩ := (persist_iff s).mp (eventual_learning.2.1 s h)
  apply wait_learns
  refine ⟨n+t,fun k hk => ?_⟩
  simp [recode,before, show ¬ k < t by omega,show ¬ n+t < t by omega,
    tail k (by omega),tail (n+t) (by omega)]

theorem omitted_history (t : Nat) :
    classOne (switch (t+1)) ∧ ¬ classOne (recode (before t) (switch (t+1))) := by
  refine ⟨Or.inr ⟨_,rfl⟩,?_⟩
  rintro (eq | ⟨n,eq⟩)
  · have bad := congrFun eq t
    simp [green,recode,before,switch_eq] at bad
  have first := congrFun eq t
  have next := congrFun eq (t+1)
  have low : ¬ t+1 < t := by omega
  simp [recode,before,low,switch_eq] at first next
  omega

theorem sharp_wait (d : Nat) (s : Stream) :
    Respects (waitFor d) (fun t => t = d) ∧ waitFor d d s = none ∧
    waitFor d (d+1) s = some (persist (d+1) s) ∧
    OnSample (before (d+1)) s (persist (d+1) s) := by
  exact ⟨wait_neutral (by intro t eq; exact Nat.le_of_eq eq), by simp [waitFor],
    by simp [waitFor],(fit_history _ _).1⟩

theorem delay_cost (d : Nat) (r : Learner) (u : Uses r)
    (live : ∃ s, r d s ≠ none) (cuts : Nat → Prop) (ok : Respects r cuts) :
    ∀ t, cuts t → t < d := by
  obtain ⟨s,h⟩ := live
  intro t ht
  exact Nat.lt_of_not_le (fun e => h (forced_silence u ok ht e s))
end Boundary

/-!
## Related arguments

Can the record of earlier projections distinguish green from grue while giving a new name for
green its due?
-/

namespace Exchange
open Reconstruction
variable {E N : Type}
abbrev Paint (E : Type) := E → Bool
abbrev Meaning (E N : Type) := N → Paint E → Paint E

inductive Use where | conclusion | condition | considered
  deriving DecidableEq
open Use

structure Entry (N : Type) where
  role : Use
  label : N

open scoped Classical in
noncomputable def count (R : N → N → Prop) (name : N) : List (Entry N) → Nat
  | [] => 0
  | i :: history =>
    (if i.role = conclusion ∧ R name i.label then 1 else 0) + count R name history

noncomputable def advice (R : N → N → Prop) (g r : N) (h : List (Entry N)) :=
  favour (count R g h,count R r h)

def Seen (d : Meaning E N) (early a : Paint E) (i j : N) :=
  OnSample early (d i a) (d j a)
def Ext (d : Meaning E N) (a : Paint E) (i j : N) := d i a = d j a
def Fixed (d : Meaning E N) (early a : Paint E) (i j : N) :=
  ∀ b, OnSample early a b → Ext d b i j

theorem alias_count (R : N → N → Prop) (g k : N)
    (alias : ∀ i, R g i ↔ R k i) (history : List (Entry N)) :
    count R g history = count R k history := by
  induction history with
  | nil => rfl
  | cons x xs ih => simp only [count,ih]; split <;> split <;> grind

theorem align (d : Meaning E N) (early a : Paint E) (g r : N)
    (same : OnSample early (d g a) (d r a)) (h : List (Entry N)) :
    advice (Seen d early a) g r h = none := by
  have link (i : N) : Seen d early a g i ↔ Seen d early a r i := by
    constructor
    · exact fun e x y => (same x y).symm.trans (e x y)
    exact fun e x y => (same x y).trans (e x y)
  unfold advice
  rw [alias_count _ g r link h]
  simp [favour]

inductive Word where | greenName | grueName | geen | grueTwin | marked
  deriving DecidableEq
open Word

def language (early : Paint E) : Meaning E Word
  | greenName => id
  | grueName => recode early
  | geen => fun a i => if early i then a i else a i
  | grueTwin => recode early
  | marked => fun _ => green

def record : List (Entry Word) := [⟨conclusion,greenName⟩,⟨condition,grueName⟩,
    ⟨considered,grueName⟩]

theorem bayne (early a : Paint E) (h : List (Entry Word)) :
    count (Ext (language early) a) greenName h = count (Ext (language early) a) geen h ∧
    count (Fixed (language early) early a) greenName h =
      count (Fixed (language early) early a) geen h ∧
    count Eq greenName record ≠ count Eq geen record := by
  have equivalent (b : Paint E) : language early geen b = language early greenName b := by
    funext i
    simp [language]
  refine ⟨alias_count _ _ _ ?_ h,alias_count _ _ _ ?_ h,?_⟩
  · intro i
    simp only [Ext,equivalent]
  · intro i
    simp only [Fixed,Ext,equivalent]
  simp [record,count]

theorem sample_failure (early a : Paint E) (h : List (Entry Word)) :
    advice (Seen (language early) early a) greenName grueName h = none :=
  align _ _ _ _ _ (invisible early a) _

theorem strict_names {early : Paint E} (i : E) (new : early i = false) (a : Paint E) :
    ¬ Ext (language early) a greenName grueName ∧
    ¬ Fixed (language early) early a greenName grueName := by
  have no : ¬ Ext (language early) a greenName grueName :=
    fun h => (disagree_iff early a i).mpr new (congrFun h i)
  exact ⟨no,fun h => no (h a (fun _ _ => rfl))⟩

def single (w : Word) : List (Entry Word) := [⟨conclusion,w⟩]

theorem one (R : Word → Word → Prop) (w : Word) :
    (R greenName w → ¬ R grueName w → advice R greenName grueName (single w) = some true) ∧
    (¬ R greenName w → R grueName w → advice R greenName grueName (single w) = some false) ∧
    (¬ R greenName w → ¬ R grueName w → advice R greenName grueName (single w) = none) := by
  refine ⟨?_,?_,?_⟩ <;> intro a b <;> simp [advice,single,count,a,b,favour]

theorem roles {early : Paint E} (i : E) (new : early i = false) (a : Paint E) :
    advice Eq greenName grueName (single geen) = none ∧
    advice (Fixed (language early) early a) greenName grueName (single geen) = some true ∧
    advice (Fixed (language early) early a) greenName grueName record = some true ∧
    advice Eq greenName grueName (record.map fun e => ⟨conclusion,e.label⟩) = some false := by
  let f := Fixed (language early) early a
  have gg : f greenName greenName := fun _ _ => rfl
  have alias : f greenName geen := by
    intro b _
    exact funext (fun i => by simp [language])
  have no : ¬ f grueName greenName :=
    fun h => (strict_names i new a).2 (fun b hb => (h b hb).symm)
  refine ⟨(one ..).2.2 (by decide) (by decide),(one ..).1 alias
    (fun h => no (fun b hb => (h b hb).trans (alias b hb).symm)),?_,?_⟩
  · change advice f _ _ _ = _
    simp [advice,record,count,gg,no,favour]
  simp [advice,record,count,favour]

noncomputable def actualAdvice (early a : Paint E) :=
  advice (Ext (language early) a) greenName grueName (single marked)
noncomputable def stableAdvice (early : Paint E) (h : List (Entry Word)) (a : Paint E) :=
  advice (Fixed (language early) early a) greenName grueName h

theorem leak {early : Paint E} (i : E) (new : early i = false) :
    actualAdvice early green = some true ∧
    actualAdvice early (recode early green) = some false ∧
    ¬ SampleOnly early (actualAdvice early) ∧
    stableAdvice early (single marked) green = none := by
  have gap : recode early green ≠ green :=
    fun h => (strict_names i new green).1 h.symm
  have a : actualAdvice early green = some true := (one ..).1 rfl gap
  have b : actualAdvice early (recode early green) = some false :=
    (one ..).2.1 gap (definitional_symmetry early green)
  refine ⟨a,b,?_,(one ..).2.2 ?_ ?_⟩
  · intro rule
    have eq := rule _ _ (invisible early green)
    rw [a,b] at eq
    cases eq
  · exact fun h => gap (h _ (invisible early green))
  exact fun h => gap (h green (fun _ _ => rfl))

theorem determined (early : Paint E) (h : List (Entry Word)) :
    SampleOnly early (stableAdvice early h) := by
  intro a b ab
  have equal : Fixed (language early) early a = Fixed (language early) early b := by
    funext x y
    apply propext
    constructor
    · exact fun k c bc => k c (fun i hi => (ab i hi).trans (bc i hi))
    exact fun k c ac => k c (fun i hi => (ab i hi).symm.trans (ac i hi))
  unfold stableAdvice
  rw [equal]

def translate : Word → Word
  | greenName => grueName
  | grueName => greenName
  | geen => grueTwin
  | grueTwin => geen
  | marked => marked
def change (i : Entry Word) := { i with label := translate i.label }

theorem meaning (early a : Paint E) (i : Word) :
    language early (translate i) (recode early a) = language early i a := by
  cases i <;> funext j <;> cases e : early j <;> simp [translate,language,recode,e]

theorem translating (early a : Paint E) (i j : Word) :
    Fixed (language early) early (recode early a) (translate i) (translate j) ↔
      Fixed (language early) early a i j := by
  constructor
  · intro h b hb
    have e := h (recode early b)
      (fun k hk => by simp [recode,hk,hb k hk])
    simpa only [Ext,meaning] using e
  intro h b hb
  have start : OnSample early a (recode early b) :=
    fun k hk => (invisible early a k hk).trans ((hb k hk).trans (invisible early b k hk))
  have e := h (recode early b) start
  unfold Ext at e ⊢
  rw [← meaning early (recode early b) i,← meaning early (recode early b) j,
      definitional_symmetry] at e
  exact e

theorem counts (early a : Paint E) (w : Word) (h : List (Entry Word)) :
    count (Fixed (language early) early (recode early a)) (translate w) (h.map change) =
    count (Fixed (language early) early a) w h := by
  induction h with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,count,ih,change]
    have h := translating early a w t.label
    split <;> split <;> grind

theorem covariance (early a : Paint E) (h : List (Entry Word)) :
    stableAdvice early (h.map change) (recode early a) =
      reverseVote (stableAdvice early h a) := by
  unfold stableAdvice advice
  rw [show greenName = translate grueName from rfl]
  have x := counts early a greenName h
  have y := counts early a grueName h
  change count _ grueName _ = _ at x
  rw [x,y]
  exact (project_history ..).1

theorem fixed_record {early : Paint E} (i : E) (new : early i = false) :
    ¬ Neutral early reverseVote (stableAdvice early record) ∧
    (∀ h : List (Entry Word), h.map change = h → ∀ a, stableAdvice early h a = none) := by
  constructor
  · intro symm
    have eq := ((abstention_iff (determined early record)).mp symm) green
    have g := (roles i new green).2.2.1
    have e := eq.symm.trans g
    cases e
  intro h eq
  apply (abstention_iff (determined early h)).mp
  intro a
  simpa only [eq] using covariance early a h

theorem balanced {early : Paint E} (i : E) (new : early i = false) (a : Paint E) :
    stableAdvice early [⟨conclusion,geen⟩,⟨conclusion,grueName⟩] a = none := by
  let f := Fixed (language early) early a
  have gg : f greenName geen := by
    intro b _
    exact funext (fun i => by simp [language])
  have rr : f grueName grueName := fun _ _ => rfl
  have gr : ¬ f greenName grueName := (strict_names i new a).2
  have rg : ¬ f grueName geen :=
    fun h => gr (fun b hb => (gg b hb).trans (h b hb).symm)
  change advice f _ _ _ = _
  simp [advice,count,gg,rr,gr,rg,favour]

def ready (early a : Paint E) (w : Word) :=
  Supports early (language early w a) green ∧ ∃ i, early i = false

def conflict (early : Paint E) (w v : Word) :=
  ∃ i, early i = false ∧ ∀ b, language early w b i ≠ language early v b i

def overrides (early a : Paint E) (R : Word → Word → Prop)
    (h : List (Entry Word)) (w v : Word) :=
  ready early a w ∧ conflict early w v ∧ count R v h < count R w h

def preferred (early a : Paint E) (R : Word → Word → Prop)
    (h : List (Entry Word)) (w v : Word) :=
  ready early a w ∧ ((ready early a v ∧ conflict early w v) → overrides early a R h w v)

theorem bayne_step {early a : Paint E} (obs : Supports early a green)
    (i : E) (new : early i = false) :
    count Eq geen record < count Eq greenName record ∧
    ¬ conflict early greenName geen ∧
    (∀ R, ¬ overrides early a R record greenName geen ∧
      preferred early a R record greenName geen ∧ preferred early a R record geen greenName) := by
  have no : ¬ conflict early greenName geen := by
    rintro ⟨j,_,h⟩
    exact h a (by simp [language])
  have rev : ¬ conflict early geen greenName := by
    rintro ⟨j,_,h⟩
    exact h a (by simp [language])
  have fit : ready early a geen := by
    refine ⟨⟨obs.1,?_⟩,i,new⟩
    exact fun j hj => by simpa [language] using obs.2 j hj
  exact ⟨by simp [count,record],no,fun _ => ⟨fun h => no h.2.1,
    ⟨⟨obs,i,new⟩,fun h => (no h.2).elim⟩,⟨fit,fun h => (rev h.2).elim⟩⟩⟩

theorem conflict_test {early a : Paint E} (obs : Supports early a green)
    (i : E) (new : early i = false) :
    let f := Fixed (language early) early a
    ready early a greenName ∧ ready early a grueName ∧ conflict early greenName grueName ∧
    (∀ h, preferred early a f h greenName grueName ↔ stableAdvice early h a = some true) ∧
    preferred early a f record greenName grueName ∧
    ¬ preferred early a f record grueName greenName ∧
    ¬ preferred early a f [] greenName grueName := by
  intro f
  have g : ready early a greenName := ⟨obs,i,new⟩
  have r : ready early a grueName :=
    ⟨⟨obs.1,fun j hj => (invisible early a j hj).symm.trans (obs.2 j hj)⟩,i,new⟩
  have opp : conflict early greenName grueName :=
    ⟨i,new,fun b => (disagree_iff early b i).mpr new⟩
  have rev : conflict early grueName greenName :=
    ⟨i,new,fun b => Ne.symm ((disagree_iff early b i).mpr new)⟩
  have iffVote (h) : preferred early a f h greenName grueName ↔ stableAdvice early h a = some true := by
    unfold stableAdvice advice
    rw [(project_history ..).2]
    exact ⟨fun h => (h.2 ⟨r,opp⟩).2.2,fun better => ⟨g,fun _ => ⟨g,opp,better⟩⟩⟩
  have chosen := (iffVote record).mpr (roles i new a).2.2.1
  refine ⟨g,r,opp,iffVote,chosen,?_,?_⟩
  · intro p
    exact Nat.lt_asymm (chosen.2 ⟨r,opp⟩).2.2 (p.2 ⟨g,rev⟩).2.2
  intro p
  exact (Nat.lt_irrefl 0) (p.2 ⟨r,opp⟩).2.2

theorem return_to_sample {early : Paint E} (i : E) (new : early i = false)
    (old : ∃ j, early j = true) :
    Supports early green green ∧ Supports early green (recode early green) ∧
    (∀ rule, SampleOnly early rule → ¬ Neutral early (recode early) rule) ∧
    stableAdvice early record green = some true ∧
    stableAdvice early (record.map change) (recode early green) = some false := by
  have g : Supports early green green := ⟨old,fun _ _ => rfl⟩
  have pick : stableAdvice early record green = some true := (roles i new green).2.2.1
  exact ⟨g,(equal_fit ..).mp g,no_neutral_prediction i new,pick,
    by rw [covariance,pick]; rfl⟩
end Exchange

end Philosophy.Arguments.Grue
end
