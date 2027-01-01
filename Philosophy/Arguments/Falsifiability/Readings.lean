module

public import Philosophy.Arguments.Falsifiability.Reconstruction

/-!
# Popper — Falsifiability

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Falsifiability

/-!
## Alternative premises

Does perpetual repeatability of failures allow a finite decision?
-/

namespace Alternatives
open Reconstruction

def delay (n i : Nat) : Bool := decide (i < n)

def admitted (onsets : Nat → Prop) (w : World Nat) :=
  Law w ∨ ∃ k, onsets k ∧ w = delay k

def reliable (onsets : Nat → Prop) (p : Plan Nat) :=
  ∀ w, admitted onsets w → (run p w = true ↔ Law w)

theorem repeats {S : Nat → Prop} {w : World Nat} (h : admitted S w) :
    ∀ i j, i ≤ j → w i = false → w j = false := by
  intro i j le fail
  rcases h with law | ⟨k,_,rfl⟩
  · exact False.elim (Bool.noConfusion ((law i).symm.trans fail))
  · simp [delay] at fail ⊢
    omega

theorem single (S : Nat → Prop) (N : Nat) (bound : ∀ k, S k → k ≤ N) :
    reliable S (.ask N (.stop true) (.stop false)) := by
  intro w h
  simp [run]
  refine ⟨?_,fun law => law N⟩
  intro pass
  rcases h with law | ⟨k,hk,rfl⟩
  · exact law
  · simp [delay] at pass
    exact False.elim (Nat.not_le_of_gt pass (bound k hk))

theorem cutoff (S : Nat → Prop) :
    (∃ p, reliable S p) ↔ ∃ N, ∀ k, S k → k ≤ N := by
  refine ⟨?_,fun ⟨n,h⟩ => ⟨_,single S n h⟩⟩
  rintro ⟨p,ok⟩
  refine ⟨(passPath p).sum,?_⟩
  intro k hk
  apply Classical.byContradiction
  intro after
  have all : ∀ xs : List Nat, ∀ i ∈ xs, i ≤ xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro i hi
      rw [List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := ih i hi
        omega
  have fits : Fits (passPath p) (fun _ => true) (delay k) := by
    intro i hi
    have := all _ i hi
    exact decide_eq_true (by omega : i < k)
  have law := (ok (delay k) (.inr ⟨k,hk,rfl⟩)).mp
    ((pass_path_invariant p _ fits).trans ((ok _ (.inl (fun _ => rfl))).mpr (fun _ => rfl)))
  simpa [delay] using law k

theorem unbounded : ¬ ∃ p, reliable (fun _ => True) p := by
  intro h
  obtain ⟨n,b⟩ := (cutoff _).mp h
  exact Nat.not_succ_le_self n (b (n+1) trivial)

theorem eventual {S : Nat → Prop} {w : World Nat} (h : admitted S w) :
    ∃ N, ∀ i ≥ N, (w i = true ↔ Law w) := by
  rcases h with law | ⟨k,_,rfl⟩
  · exact ⟨0,fun i _ => ⟨fun _ => law,fun _ => law i⟩⟩
  · refine ⟨k,fun i hi => ⟨?_,fun law => law i⟩⟩
    intro pass
    exact False.elim (Nat.not_le_of_gt (of_decide_eq_true pass : i < k) hi)
end Alternatives

/-!
## Boundary case

What must an instrument establish before one contrary reading refutes a law?
-/

namespace Boundary
open Reconstruction
variable {X J : Type}

abbrev Devices (J : Type) := J → Bool → Bool
abbrev Query (X J : Type) := J × Sum Bool X
def view (d : Devices J) (w : World X) : World (Query X J) :=
  fun q => d q.1 (Sum.elim id w q.2)
def Sensitive (d : Devices J) (j : J) := d j true ≠ d j false
def Enough (allowed : Devices J → Prop) (js : List J) :=
  ∀ d, allowed d → ∃ j ∈ js, Sensitive d j
def Valid (allowed : Devices J → Prop) (p : Plan (Query X J)) :=
  ∀ d, allowed d → ∀ w, run p (view d w) = true ↔ Law w

theorem refute (w : World X) (x : X) (d : Devices J) (j : J)
    (diff : view d w (j,.inl true) ≠ view d w (j,.inr x)) : ¬ Law w := by
  intro law
  exact diff (congrArg (d j) (law x).symm)

theorem calibrate (f : Bool → Bool) :
    (∀ b, f b = f true → b = true) ↔ f true ≠ f false := by
  constructor
  · intro h eq
    exact Bool.false_ne_true (h false eq.symm)
  intro ne b e
  cases b
  · exact (ne e.symm).elim
  rfl

def probes {A : Type} : Plan A → List A
  | .stop _ => []
  | .ask x y n => x :: (probes y ++ probes n)

theorem same_run {A : Type} (p : Plan A) (u v : World A)
    (same : ∀ q ∈ probes p, u q = v q) : run p u = run p v := by
  induction p with
  | stop => rfl
  | ask x y n ih jh =>
    have here := same x List.mem_cons_self
    have left := ih (fun q h => same q (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have right := jh (fun q h => same q (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    simp [run,here,left,right]

theorem need_panel {allowed : Devices J → Prop} (x : X) (p : Plan (Query X J))
    (ok : Valid allowed p) : Enough allowed ((probes p).map Prod.fst) := by
  intro d good
  apply Classical.byContradiction
  intro none
  have same : run p (view d (fun _ => true)) = run p (view d (fun _ => false)) := by
    apply same_run
    rintro ⟨j,b|y⟩ mem
    · rfl
    have incl := List.mem_map_of_mem (f := Prod.fst) mem
    exact Classical.byContradiction (fun diff => none ⟨j,incl,diff⟩)
  have yes := (ok d good _).mpr (show Law (fun _ => true) from fun _ => rfl)
  rw [same] at yes
  exact Bool.false_ne_true ((ok d good _).mp yes x)

theorem need_coverage {allowed : Devices J → Prop} (x : X) (d : Devices J)
    (good : allowed d) (p : Plan (Query X J)) (ok : Valid allowed p) :
    ∃ xs : List X, ∀ y, y ∈ xs := by
  classical
  let pick : Query X J → X := fun q => Sum.elim (fun _ => x) id q.2
  refine ⟨(probes p).map pick,fun y => ?_⟩
  apply Classical.byContradiction
  intro missed
  let w : World X := fun z => decide (z ≠ y)
  have same : run p (view d (fun _ => true)) = run p (view d w) := by
    apply same_run
    rintro ⟨j,b|z⟩ mem
    · rfl
    have ne : z ≠ y := fun e => missed (e ▸ List.mem_map_of_mem (f := pick) mem)
    exact congrArg (d j) (show true = w z by simp [w,ne])
  have yes := (ok d good _).mpr (show Law (fun _ => true) from fun _ => rfl)
  rw [same] at yes
  have bad := (ok d good w).mp yes y
  simp [w] at bad

def scan (xs : List X) : List J → Plan (Query X J)
  | [] => .stop true
  | j :: js =>
    let later := scan xs js
    let compare : Bool → Plan (Query X J) := fun expect =>
      xs.foldr (fun x cont => if expect then .ask (j,.inr x) cont (.stop false)
        else .ask (j,.inr x) (.stop false) cont) later
    .ask (j,.inl true) (compare true) (compare false)

theorem batch (xs : List X) (j : J) (p : Plan (Query X J)) (d : Devices J)
    (w : World X) (b : Bool) :
    run (xs.foldr (fun x cont => if b then Plan.ask (j,.inr x) cont (.stop false)
      else .ask (j,.inr x) (.stop false) cont) p) (view d w) = true ↔
    (∀ x ∈ xs, d j (w x) = b) ∧ run p (view d w) = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases b <;> cases e : d j (w x) <;> simp [run,view,e] at ih ⊢ <;> simp_all

theorem scan_iff (xs : List X) (js : List J) (d : Devices J) (w : World X) :
    run (scan xs js) (view d w) = true ↔
    ∀ j ∈ js, ∀ x ∈ xs, d j (w x) = d j true := by
  induction js with
  | nil => simp [scan,run]
  | cons j js ih =>
    rw [scan,run]
    simp only [List.forall_mem_cons]
    have ref : view d w (j,.inl true) = d j true := rfl
    rw [ref]
    cases e : d j true <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    · simpa only [ih,Bool.false_eq_true,ite_true,ite_false] using batch xs j (scan xs js) d w false
    simpa only [ih,Bool.false_eq_true,ite_true,ite_false] using batch xs j (scan xs js) d w true

theorem instrument_iff (x : X) (allowed : Devices J → Prop) (nonempty : ∃ d, allowed d) :
    (∃ p : Plan (Query X J), Valid allowed p) ↔
      (∃ xs : List X, ∀ y, y ∈ xs) ∧ ∃ js, Enough allowed js := by
  constructor
  · rintro ⟨p,ok⟩
    obtain ⟨d,h⟩ := nonempty
    exact ⟨need_coverage x d h p ok,_,need_panel x p ok⟩
  rintro ⟨⟨xs,cover⟩,js,panel⟩
  refine ⟨scan xs js,?_⟩
  intro d h w
  rw [scan_iff]
  obtain ⟨j,m,sens⟩ := panel d h
  exact ⟨fun all z => (calibrate (d j)).mpr sens _ (all _ m z (cover z)),
    fun law _ _ z _ => by rw [law z]⟩

def AnyWorking (d : Devices J) := ∃ j, Sensitive d j

theorem backup :
    (∃ p : Plan (Query Bool Bool), Valid AnyWorking p) ∧
    (∀ j : Bool, ∃ d : Devices Bool, AnyWorking d ∧ ¬ Sensitive d j) := by
  have witness (j : Bool) : ∃ d : Devices Bool, AnyWorking d ∧ ¬ Sensitive d j := by
    let d : Devices Bool := fun k x => if k = j then true else !x
    exact ⟨d, ⟨!j,by cases j <;> simp [Sensitive,d]⟩,by simp [Sensitive,d]⟩
  obtain ⟨d,good,_⟩ := witness true
  refine ⟨(instrument_iff true _ ⟨d,good⟩).mpr ⟨⟨[false,true], by simp⟩,[false,true],?_⟩,witness⟩
  rintro f ⟨j,s⟩
  exact ⟨j,by cases j <;> decide,s⟩

theorem unbounded_search :
    ¬ ∃ p : Plan (Query Unit Nat), Valid AnyWorking p := by
  have witness : ∃ d : Devices Nat, AnyWorking d :=
    ⟨fun _ b => b,0,by simp [Sensitive]⟩
  intro ex
  obtain ⟨js,panel⟩ := ((instrument_iff () _ witness).mp ex).2
  have all : ∀ i : Nat, i ∈ js := by
    intro i
    let d : Devices Nat := fun j b => if i = j then b else false
    obtain ⟨j,mem,ok⟩ := panel d ⟨i,by simp [Sensitive,d]⟩
    by_cases e : i = j
    · exact e.symm ▸ mem
    simp [Sensitive,d,e] at ok
  exact open_domain (adaptive_decision_iff.mpr ⟨js,all⟩)

def BreakLaw (overloaded broken : World X) :=
  ∀ x, overloaded x = true → broken x = true

def Refutation (holds high : X → Prop) :=
  ∀ a b : World X, (∀ x, holds x → b x = false) →
    (∀ x, high x → a x = true) → ¬ BreakLaw a b

theorem alignment (holds high : X → Prop) :
    Refutation holds high ↔ ∃ x, holds x ∧ high x := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h (fun x => decide (high x)) (fun x => decide (¬ holds x))
    · intro x t
      simp [t]
    · intro x t
      simp [t]
    intro x hit
    exact decide_eq_true (fun yes => no ⟨x,yes,of_decide_eq_true hit⟩)
  rintro ⟨x,yes,known⟩ a b held overload law
  exact Bool.false_ne_true ((held x yes).symm.trans (law x (overload x known)))

theorem different_units :
    ¬ Refutation (fun i : Nat => i ≠ 0) (fun i => i = 0) ∧
    Refutation (fun i : Nat => i ≠ 0) (fun i => i = 1) := by
  rw [alignment,alignment]
  exact ⟨fun ⟨_,ne,eq⟩ => ne eq,1,by decide,rfl⟩

def qualifies (a b : World X) : World X := fun x => !(a x) || b x

theorem recover_law (a b : World X) : Law (qualifies a b) ↔ BreakLaw a b := by
  simp [Law,qualifies,BreakLaw]
  constructor
  · intro h x ok
    simpa [ok] using h x
  intro h x
  cases e : a x
  · simp
  simp [h x e]

theorem all_overloaded (xs : List X) :
    (∀ b : World X, (∀ x ∈ xs, b x = true) → BreakLaw (fun _ => true) b) ↔
    ∀ x, x ∈ xs := by
  constructor
  · intro h
    apply ((verification_iff xs (fun _ => true)).mp ?_).1
    exact fun b d x => h b d x rfl
  exact fun cover b pass x _ => pass x (cover x)

theorem translated_plan (x : X) (allowed : Devices J → Prop) (nonempty : ∃ d, allowed d) :
    (∃ p : Plan (Query X J), ∀ d, allowed d → ∀ a b,
      run p (view d (qualifies a b)) = true ↔ BreakLaw a b) ↔
    (∃ xs : List X, ∀ y, y ∈ xs) ∧ ∃ js, Enough allowed js := by
  rw [← instrument_iff x allowed nonempty]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,fun d g w => ?_⟩
    have eq : qualifies (fun _ => true) w = w := by funext y; simp [qualifies]
    rw [← eq]
    exact (h d g _ _).trans (recover_law _ _).symm
  rintro ⟨p,h⟩
  exact ⟨p,fun d g a b => (h d g _).trans (recover_law a b)⟩

def mimic (loaded valid : Bool) := if loaded then !valid else valid

theorem unmatched :
    mimic false true ≠ mimic true true ∧
    mimic false true = mimic true false ∧
    (∃ f : Bool → Bool → Bool, f false true ≠ f true true ∧
      f true true = f true false) := by
  exact ⟨by decide,rfl,fun load _ => !load,by decide,rfl⟩

theorem matched (f : Bool → Bool → Bool) (loaded : Bool) (a b : World X) (x : X)
    (diff : f loaded true ≠ f loaded (qualifies a b x)) :
    a x = true ∧ b x = false ∧ ¬ BreakLaw a b := by
  have fail : qualifies a b x = false := by
    cases eq : qualifies a b x
    · rfl
    exact (diff (congrArg (f loaded) eq.symm)).elim
  have bad : a x = true ∧ b x = false := by simpa [qualifies] using fail
  exact ⟨bad.1,bad.2,fun law => Bool.false_ne_true (bad.2.symm.trans (law x bad.1))⟩

theorem response_only (sensor : Bool → Bool → Bool) (load : Bool) (a b : World X) (x : X)
    (diff : sensor load true ≠ sensor load (b x)) :
    b x = false ∧ (a x = true → ¬ BreakLaw a b) := by
  have fail : b x = false := by
    cases e : b x
    · rfl
    exact (diff (congrArg (sensor load) e.symm)).elim
  exact ⟨fail, fun over law => Bool.false_ne_true (fail.symm.trans (law x over))⟩

def StrengthBlind (decideFrom : World Bool → Bool → Bool) :=
  ∀ a b : World Bool, decideFrom b (a false) = true ↔ BreakLaw a b

theorem identical_breaks :
    BreakLaw Bool.not Bool.not ∧ ¬ BreakLaw (fun _ : Bool => true) Bool.not ∧
    ¬ ∃ decideFrom, StrengthBlind decideFrom := by
  have good : BreakLaw Bool.not Bool.not := fun _ h => h
  have bad : ¬ BreakLaw (fun _ : Bool => true) Bool.not :=
    fun law => Bool.false_ne_true (law true rfl)
  refine ⟨good,bad,?_⟩
  rintro ⟨f,h⟩
  exact bad ((h _ Bool.not).mp ((h _ _).mpr good))
end Boundary

/-!
## Related arguments

When a law has been contradicted, how much of the contradiction had to appear in any single
observation?
-/

namespace Exchange
open Reconstruction

inductive Visit where | east | west | north | south
  deriving DecidableEq
open Visit

structure Circle where
  d : Int
  a : Int
  b : Int
  c : Int
  positive : 0 < d

/-- Circle equation d (x² + y²) = a x + b y + c,
evaluated at (±1,0) and (0,±r). -/
def Matches (q : Circle) (r : Int) : Visit → Prop
  | east => q.d = q.a + q.c
  | west => q.d = -q.a + q.c
  | north => q.d*(r*r) = q.b*r + q.c
  | south => q.d*(r*r) = -(q.b*r) + q.c

def Covers (r : Int) (tested : Visit → Prop) := ∃ q, ∀ i, tested i → Matches q r i

theorem shape (r : Int) (p : 0 < r) :
    Covers r (fun _ => True) ↔ r = 1 := by
  constructor
  · rintro ⟨q,k⟩
    have a := k east trivial
    have b := k west trivial
    have c := k north trivial
    have d := k south trivial
    simp only [Matches] at a b c d
    have g : q.d*(r*r) = q.d := by omega
    have z : q.d*(r*r) = q.d*1 := by simpa using g
    have e := Int.eq_of_mul_eq_mul_left (by have := q.positive; omega : q.d ≠ 0) z
    by_cases h : 1 < r
    · have t := Int.mul_lt_mul_of_pos_left h p
      omega
    omega
  rintro rfl
  exact ⟨⟨1,0,0,1,by decide⟩,fun i _ => by cases i <;> rfl⟩

def missing : Visit → Circle
  | east => ⟨1,3,0,4,by decide⟩
  | west => ⟨1,-3,0,4,by decide⟩
  | north => ⟨2,0,-3,2,by decide⟩
  | south => ⟨2,0,3,2,by decide⟩

theorem triples (i : Visit) : Covers 2 (fun j => j ≠ i) := by
  refine ⟨missing i,?_⟩
  intro j n
  cases j <;> cases i <;> first | contradiction | rfl

theorem observation (s : Visit → Prop) :
    ¬Covers 2 s ↔ ∀ i, s i := by
  constructor
  · intro n i
    apply Classical.byContradiction
    intro h
    obtain ⟨q,k⟩ := triples i
    exact n ⟨q,fun j hj => k j (fun e => h (e ▸ hj))⟩
  rintro yes ⟨q,k⟩
  exact (show (2 : Int) ≠ 1 by decide) ((shape _ (by decide : (0 : Int) < 2)).mp
    ⟨q,fun i _ => k i (yes i)⟩)

theorem combination :
    Covers 2 (fun i => i ≠ south) ∧ Covers 2 (fun i => i ≠ north) ∧
    ¬ Covers 2 (fun i => i ≠ south ∨ i ≠ north) ∧
    Covers 1 (fun _ => True) :=
  ⟨triples _,triples _,(observation _).mpr (by intro i; cases i <;> decide),
    (shape 1 (by decide)).mpr rfl⟩

def image (scale r : Int) : Prop := 0 < r ∧ 0 < scale ∧ scale*r = 2
def circles (r : Int) := Covers r (fun _ => True)
def rejects (allowed : Int → Prop) :=
  ∀ s r, allowed s → image s r → ¬circles r

theorem calibration (allowed : Int → Prop) :
    rejects allowed ↔ ¬allowed 2 := by
  constructor
  · exact fun k h => k 2 1 h ⟨by decide,by decide,rfl⟩ combination.2.2.2
  intro n s r h m c
  have q := (shape _ m.1).mp c
  have z := m.2.2
  rw [q,Int.mul_one] at z
  exact n (z ▸ h)

theorem repeated (observers : Nat) :
    (∃ s r, circles r ∧ ∀ i : Nat, i < observers → image s r) ∧
    (∃ s r, ¬circles r ∧ ∀ i : Nat, i < observers → image s r) ∧
    rejects (fun s => s = 1) ∧ ¬rejects (fun _ => True) :=
  ⟨⟨2,1,combination.2.2.2,fun _ _ => ⟨by decide,by decide,rfl⟩⟩,
    ⟨1,2,(observation _).mpr (fun _ => trivial),fun _ _ => ⟨by decide,by decide,rfl⟩⟩,
    (calibration _).mpr (by decide),fun h => (calibration _).mp h trivial⟩

def bounded (a b : Int) (r : Int) := 0 < r ∧ a ≤ r ∧ r ≤ b

theorem interval (a b : Int) :
    (∀ r, bounded a b r → ¬circles r) ↔ b < 1 ∨ 1 < a := by
  constructor
  · intro h
    have z := fun g => h 1 g combination.2.2.2
    unfold bounded at z
    apply Classical.byContradiction; intro k; apply z; omega
  intro h r m c
  have := (shape _ m.1).mp c
  unfold bounded at m
  omega

namespace Records
variable {X I S : Type}
abbrev Statement (X : Type) := World X → Prop
def clean : World X := fun _ => true
def fits (origin : I → S) (says : I → Statement X) (w : World X) :=
  ∃ exception : S, ∀ i, origin i ≠ exception → says i w

def settles (origin : I → S) (says : I → Statement X) (p : Statement X) :=
  ∀ w, fits origin says w → p w

variable (origin : I → S) (says : I → Statement X)

theorem conflict (s : S) :
    settles origin says (fun w => ¬Law w) ↔
    ∃ i j, origin i ≠ origin j ∧ ¬ says i clean ∧ ¬ says j clean := by
  constructor
  · intro k
    have more (b : S) : ∃ i, origin i ≠ b ∧ ¬ says i clean := by
      apply Classical.byContradiction
      intro h
      exact k clean ⟨b,fun i n => Classical.byContradiction fun a => h ⟨i,n,a⟩⟩ (fun _ => rfl)
    obtain ⟨i,_,n⟩ := more s
    obtain ⟨j,z,t⟩ := more (origin i)
    exact ⟨j,i,z,t,n⟩
  rintro ⟨i,j,k,p,q⟩ w ⟨s,g⟩ h
  have e : w = clean := funext h
  subst w
  by_cases u : origin i = s
  · exact q (g j (fun v => k (u.trans v.symm)))
  exact p (g i u)

theorem independent {p : Statement X} (i j : I) (d : origin i ≠ origin j)
    (a : ∀ w, says i w → p w) (b : ∀ w, says j w → p w) :
    settles origin says p := by
  rintro w ⟨s,h⟩
  by_cases u : origin i = s
  · exact b w (h j (fun v => d (u.trans v.symm)))
  exact a w (h i u)

theorem copies (s : S) (I X : Type) (t : I → Statement X) :
    fits (fun _ => s) t clean ∧ ¬settles (fun _ => s) t (fun w => ¬Law w) := by
  have k : fits (fun _ => s) t clean := ⟨s,fun _ h => (h rfl).elim⟩
  exact ⟨k,fun h => h clean k (fun _ => rfl)⟩

abbrev Bird := Bool × Bool
def white (family : Bool) (w : World Bird) := ∀ i, w (family,i) = false
def oneFamily (a : Bool) : World Bird := fun x => !(x.1 == a)
def familyReport (i : Bool) := white i

theorem separate :
    fits id familyReport (fun _ => false) ∧
    (∀ i, fits id familyReport (oneFamily i)) ∧
    settles id familyReport (fun w => ¬Law w) ∧
    ¬ (∃ x, settles id familyReport (fun w => w x = false)) ∧
    ¬ (∃ a, settles id familyReport (white a)) := by
  have k (i : Bool) : fits id familyReport (oneFamily i) := by
    refine ⟨!i,?_⟩
    intro j h x
    cases i <;> cases j <;> simp [oneFamily] at h ⊢
  have n : ¬ (∃ x, settles id familyReport (fun w => w x = false)) := by
    rintro ⟨⟨b,i⟩,e⟩
    have z := e _ (k (!b))
    cases b <;> contradiction
  refine ⟨⟨false,fun _ _ _ => rfl⟩,k,(conflict id familyReport false).mpr
    ⟨false,true,by decide,fun z => Bool.noConfusion (z true),fun z => Bool.noConfusion (z true)⟩,
    n,?_⟩
  rintro ⟨a,h⟩
  exact n ⟨(a,false),fun w g => h w g false⟩

def attributed (_ : Bool) := white false

theorem same_origin (g : Bool → Bool) :
    (settles g attributed (white false) ↔ g false ≠ g true) ∧
    (settles g attributed (fun w => ¬Law w) ↔ g false ≠ g true) ∧
    fits g attributed (oneFamily false) := by
  have h : g false ≠ g true → settles g attributed (white false) :=
    fun n => independent g attributed false true n (fun _ => id) (fun _ => id)
  have s : settles g attributed (white false) → settles g attributed (fun w => ¬Law w) :=
    fun k w m => (law_dual w).mpr ⟨(false,true),k w m true⟩
  have d : settles g attributed (fun w => ¬Law w) → g false ≠ g true := by
    intro a eq
    obtain ⟨i,j,t,_⟩ := (conflict g attributed false).mp a
    cases i <;> cases j <;> simp_all
  exact ⟨⟨d ∘ s,h⟩,⟨d,s ∘ h⟩,false,fun _ _ _ => rfl⟩

end Records

/-- Test the broad claim that every triple can be fitted. The third
point is (0,u/v), with the first pair at (±1,0). -/
def three (u v : Int) := ∃ q, Matches q 1 east ∧ Matches q 1 west ∧
    q.d*(u*u) = q.b*u*v + q.c*(v*v)

theorem line :
    ¬ three 0 1 ∧ ∀ m, 0 < m → three 1 m := by
  constructor
  · rintro ⟨q,e,w,m⟩
    have p := q.positive
    simp [Matches] at e w m
    omega
  intro m p
  refine ⟨⟨m,0,1-m*m,m,p⟩,by simp [Matches],by simp [Matches],?_⟩
  simp [Int.sub_mul,Int.mul_assoc]

namespace Origins
open Records

variable {I S : Type}
def keeps (source : I → S) (named : I → Visit → Prop) (j : S) (x : Visit) :=
  ∃ i, source i ≠ j ∧ named i x
def notes (named : I → Visit → Prop) (i : I) (w : World Visit) :=
  ∀ x, named i x → w x = true

def orbit (w : World Visit) := Covers 2 (fun i => w i = true)

theorem deletion (source : I → S) (named : I → Visit → Prop) :
    settles source (notes named) (fun w => ¬ orbit w) ↔
      ∀ j x, keeps source named j x := by
  constructor
  · intro h j
    classical
    let w : World Visit := fun i => decide (keeps source named j i)
    have k : fits source (notes named) w :=
      ⟨j,fun i d x n => by simp only [w,decide_eq_true_eq]; exact ⟨i,d,n⟩⟩
    intro x
    have t := (observation _).mp (h w k) x
    simpa [w] using t
  rintro h w ⟨j,k⟩
  apply (observation _).mpr
  intro x
  obtain ⟨i,d,n⟩ := h j x
  exact k i d x n

def leaveOut (i x : Visit) := x ≠ i

theorem four_sources :
    (∀ i, Covers 2 (leaveOut i)) ∧
    fits id (notes leaveOut) (fun _ => true) ∧
    settles id (notes leaveOut) (fun w => ¬orbit w) ∧
    ¬ settles (fun _ : Visit => true) (notes leaveOut) (fun w => ¬orbit w) := by
  refine ⟨triples,⟨east,fun _ _ _ _ => rfl⟩,(deletion ..).mpr ?_,?_⟩
  · intro j x
    unfold keeps
    by_cases e : j ≠ east ∧ x ≠ east
    · exact ⟨east,Ne.symm e.1,e.2⟩
    by_cases f : j ≠ west ∧ x ≠ west
    · exact ⟨west,Ne.symm f.1,f.2⟩
    refine ⟨north,?_,?_⟩ <;> cases x <;> cases j <;> simp_all [leaveOut]
  intro h
  obtain ⟨_,k,_⟩ := (deletion ..).mp h true east
  exact k rfl
end Origins

namespace Groups
variable {X : Type}

def bits (r : X → Int) : World X := fun i => decide (r i = 1)
def legal (r : X → Int) := ∀ i, r i = 1 ∨ r i = 2
def radii (w : World X) (i : X) : Int := if w i then 1 else 2
def circular (r : X → Int) := ∀ i, circles (r i)
def decides (p : Plan X) := ∀ r, legal r → (run p (bits r) = true ↔ circular r)

theorem realize (w : World X) : legal (radii w) ∧ bits (radii w) = w := by
  constructor
  · intro i; cases e : w i <;> simp [radii,e]
  funext i; cases e : w i <;> simp [bits,radii,e]

theorem translate (r : X → Int) (h : legal r) :
    circular r ↔ Law (bits r) := by
  have c (i : X) : circles (r i) ↔ bits r i = true := by
    have := h i
    simp [circles,bits,shape (r i) (by omega)]
  exact ⟨fun k i => (c i).mp (k i),fun k i => (c i).mpr (k i)⟩

theorem contrary (xs : List X) (r : X → Int) (h : legal r) :
    (∀ s, legal s → Fits xs (bits r) (bits s) → ¬ circular s) ↔
    ∃ i ∈ xs, r i = 2 := by
  constructor
  · intro k
    have c : Forces xs (bits r) (fun w => ¬Law w) := by
      intro w f law
      obtain ⟨a,e⟩ := realize w
      exact k _ a (by rwa [e]) ((translate _ a).mpr (by rwa [e]))
    obtain ⟨i,m,g⟩ := (refutation_iff ..).mp c
    refine ⟨i,m,?_⟩
    simp [bits] at g
    exact (h i).resolve_left g
  rintro ⟨i,m,e⟩ s m' f k
  have z := (translate _ m').mp k i
  rw [f i m] at z
  simp [bits,e] at z

theorem accuracy (p : Plan X) : decides p ↔ Accurate p := by
  constructor
  · intro k w
    obtain ⟨a,e⟩ := realize w
    simpa only [translate _ a,e] using k _ a
  exact fun k r h => (k _).trans (translate _ h).symm

theorem census :
    (∃ p : Plan X, decides p) ↔ ∃ xs : List X, ∀ i, i ∈ xs := by
  simp only [accuracy,adaptive_decision_iff]

theorem delay (n : Nat) :
    ∃ r, legal r ∧ (∀ i ∈ List.range n, circles (r i)) ∧
      ¬circles (r n) ∧ ¬circular r := by
  let w : World Nat := fun i => decide (i ≠ n)
  have bad : ¬circles (radii w n) := by
    simp only [radii,w,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
    exact (observation _).mpr (fun _ => trivial)
  refine ⟨_,(realize w).1,?_,bad,fun h => bad (h n)⟩
  intro i m
  have z := Nat.ne_of_lt (List.mem_range.mp m)
  simpa [radii,w,z,circles] using combination.2.2.2

theorem two_cases :
    (∃ p : Plan Bool, decides p) ∧ ¬∃ p : Plan Nat, decides p := by
  exact ⟨census.mpr ⟨[true,false],by intro i; cases i <;> simp⟩,fun ⟨p,h⟩ =>
    open_domain ⟨p,(accuracy _).mp h⟩⟩

end Groups

namespace Records
/-- A record reports whether the historical family was white. A
negative answer need not say which member differed. -/
def file (data : Bool → Bool) (i : Bool) (w : World Bird) :=
  white false w ↔ data i = true

theorem opposing :
    (∃ w, fits id (file (fun _ => true)) w) ∧
    (∃ w, fits id (file (fun _ => false)) w) ∧
    settles id (file (fun _ => true)) (white false) ∧
    settles id (file (fun _ => false)) (fun w => ¬white false w) ∧
    fits id (file id) (oneFamily false) ∧ fits id (file id) clean := by
  have a : white false (oneFamily false) := fun _ => rfl
  have b : ¬white false clean := fun h => Bool.noConfusion (h true)
  refine ⟨⟨oneFamily false,false,fun _ _ => ⟨fun _ => rfl,fun _ => a⟩⟩,
    ⟨clean,false,fun _ _ => ⟨fun h => (b h).elim,fun e => Bool.noConfusion e⟩⟩,
    independent _ _ false true (by decide) (fun _ h => h.mpr rfl) (fun _ h => h.mpr rfl),
    independent _ _ false true (by decide) (fun _ h g => Bool.noConfusion (h.mp g))
      (fun _ h g => Bool.noConfusion (h.mp g)),⟨false,?_⟩,⟨true,?_⟩⟩
  · intro i h
    cases i
    · exact (h rfl).elim
    exact ⟨fun _ => rfl,fun _ => a⟩
  intro i h
  cases i
  · exact ⟨fun g => (b g).elim,fun e => Bool.noConfusion e⟩
  exact (h rfl).elim

end Records
end Exchange

end Philosophy.Arguments.Falsifiability
end
