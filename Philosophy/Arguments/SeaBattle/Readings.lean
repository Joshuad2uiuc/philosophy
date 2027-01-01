module

public import Philosophy.Arguments.SeaBattle.Reconstruction

/-!
# Aristotle — Tomorrow’s sea battle

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SeaBattle

/-!
## Alternative premises

When can selected futures test all predictions in a dated vocabulary?
-/

namespace Alternatives
open Reconstruction Reconstruction.Fleet
variable {H S A : Type}
def tests (s : Record H S) (t : Nat) (h : H) (chosen : H → Prop) (p : Event H) :=
  ∀ k, Together s t h k → chosen k → p k = p h

def covers (s : Record H S) (t : Nat) (h : H) (chosen : H → Prop) (obs : H → A) :=
  ∀ k, Together s t h k → ∃ u, Together s t h u ∧ chosen u ∧ obs u = obs k

theorem projection [DecidableEq A] (s : Record H S) (t : Nat) (h : H)
    (chosen : H → Prop) (here : chosen h) (obs : H → A) :
    covers s t h chosen obs ↔ ∀ f : A → Bool,
      tests s t h chosen (f ∘ obs) ↔ Decided s t h (f ∘ obs) := by
  constructor
  · intro cover f
    rw [decided_iff]
    refine ⟨fun run k hk => ?_, fun all k hk _ => all k hk⟩
    obtain ⟨u,hu,c,eq⟩ := cover k hk
    simp only [Function.comp_apply, ← eq]
    exact run u hu c
  · intro exactTest k hk
    apply Classical.byContradiction
    intro missing
    let f : A → Bool := fun x => decide (x = obs k)
    have neg : ∀ x, Together s t h x → chosen x → f (obs x) = false :=
      fun x hx c => decide_eq_false (fun eq => missing ⟨x,hx,c,eq⟩)
    have act := neg h (self _ _ _) here
    have d := (exactTest f).mp (fun x hx c => (neg x hx c).trans act.symm)
    have flaw : f (obs k) = false := ((decided_iff _ _ _ _).mp d k hk).trans act
    simp [f] at flaw

def logbook := trace Voyage.wind
def paired (v : Voyage) := v.sail = v.wind
def agrees (v : Voyage) := decide (v.sail = v.wind)

theorem individual : covers logbook 1 actual paired Voyage.sail ∧
    covers logbook 1 actual paired Voyage.wind :=
  ⟨fun k _ => ⟨_, live _ k.sail k.sail, rfl,rfl⟩,
   fun k _ => ⟨_, live _ k.wind k.wind,rfl,rfl⟩⟩

theorem joint_failure : tests logbook 1 actual paired agrees ∧
    ¬ ∃ v, Accurate agrees v ∧ Fixed logbook 1 actual v ∧ Bivalent v actual := by
  refine ⟨fun _ _ c => decide_eq_true c, ?_⟩
  intro h
  have d := (fatalist _ _ _ _).mp h
  exact Bool.false_ne_true ((decided_iff _ _ _ _).mp d _ (live _ true false))

theorem repair (v : Voyage) (hv : Together logbook 1 actual v)
    (diff : v.sail ≠ v.wind) :
    ¬ tests logbook 1 actual (fun k => paired k ∨ k = v) agrees := by
  intro h
  have eq : agrees v = true := h v hv (.inr rfl)
  exact diff (of_decide_eq_true eq)

-- Give each affirmative outcome weight n+1 and each negative one weight one.
def weight (n : Nat) (v : Voyage) := if v.wind then n+1 else 1

theorem favored (n : Nat) (pos : 0 < n) :
    weight n actual + weight n ⟨true,false,true⟩ >
      weight n ⟨true,true,false⟩ + weight n ⟨true,false,false⟩ ∧
    Split logbook 1 actual Voyage.wind ∧
    Box logbook 1 actual (fun v => v.wind = true ∨ v.wind = false) := by
  refine ⟨?_, by_wind.1, scope _ _ _ _⟩
  simp [weight,actual]
  omega

end Alternatives

/-!
## Boundary case

Does a choice that will settle tomorrow’s outcome make it inevitable before deliberation?
-/

namespace Boundary
open Reconstruction Reconstruction.Fleet
def battle (v : Voyage) := decide (v.sail = v.wind)
def plans (see : Bool → Bool) (b : Bool) :=
  ∃ f : Bool → Bool, ∀ w : Bool, battle ⟨true,f (see w),w⟩ = b

theorem information (see : Bool → Bool) (b : Bool) :
    plans see b ↔ see true ≠ see false := by
  constructor
  · rintro ⟨f,h⟩ e
    have x := h true
    have y := h false
    rw [e] at x
    cases k : f (see false) <;> simp [battle,k] at x y <;> grind
  · intro h
    refine ⟨fun signal => if signal = see true then b else !b,?_⟩
    intro w
    cases w <;> cases b <;> simp [battle,Ne.symm h]

theorem contrast :
    (∀ a b, ¬Ensures (trace battle) 1 actual Voyage.sail battle a b) ∧
    (∀ b, plans id b) ∧ (∀ b, ¬plans (fun _ => true) b) := by
  refine ⟨?_,fun b => (information id b).mpr (by decide),
    fun b h => (information _ b).mp h rfl⟩
  rintro a b ⟨_,h⟩
  have l := h _ (live battle a false) rfl
  have r := h _ (live battle a true) rfl
  cases a <;> simp [battle] at l r <;> grind

theorem return_to_verdict :
    ¬∃ v, Accurate battle v ∧ Fixed (trace battle) 1 actual v ∧ Bivalent v actual := by
  rw [fatalist]
  have split : Split (trace battle) 1 actual battle :=
    ⟨⟨_,live _ true true,rfl⟩,⟨_,live _ true false,rfl⟩⟩
  exact (open_iff _ _ _ _).mp split
def fair (v : Voyage) := v.sail && v.wind

theorem reader :
    fair ⟨true,true,true⟩ = true ∧ fair ⟨true,false,true⟩ = false ∧
    (∀ f : Bool → Bool, fair ⟨true,f false,false⟩ = false) ∧
    (∀ a, ¬Ensures (trace fair) 1 actual Voyage.sail fair a true) ∧
    Box (trace fair) 1 actual (fun k => fair k = true → k.wind = true) ∧
    ¬Box (trace fair) 1 actual (fun k => k.sail = true → k.wind = true) ∧
    ¬Decided (trace fair) 1 actual fair := by
  refine ⟨rfl,rfl,fun f => by simp [fair],?_,?_,?_,?_⟩
  · intro a h
    have e := h.2 _ (live fair a false) rfl
    simp [fair] at e
  · intro k _ hk
    exact (Bool.and_eq_true _ _ |>.mp hk).2
  · intro h
    cases h _ (live fair true false) rfl
  · exact (open_iff _ _ _ _).mp ⟨⟨_,live _ true true,rfl⟩,⟨_,live _ true false,rfl⟩⟩

-- At date two the chosen contingent order is recorded. All choices
-- and all admissible signal-weather pairs are live at date one.
abbrev Policy := Bool → Bool
abbrev Link := Bool → Bool → Prop
structure History (R : Link) where
  plan : Policy
  wind : Bool
  message : Bool
  allowed : R wind message

variable {R : Link}
def logbook (k : History R) (d : Nat) : Option Policy :=
  if 2 ≤ d then some k.plan else none
def result (p : Event Voyage) (k : History R) : Bool :=
  p ⟨true,k.plan k.message,k.wind⟩
def works (R : Link) (p : Event Voyage) (f : Policy) (b : Bool) :=
  ∀ w i, R w i → p ⟨true,f i,w⟩ = b
def can (R : Link) (p : Event Voyage) (b : Bool) := ∃ f, works R p f b

theorem plan_at_one (h : History R) (p : Event Voyage) (f : Policy) (b : Bool) :
    Ensures logbook 1 h History.plan (result p) f b ↔ works R p f b := by
  have liveNow (k : History R) : Together logbook 1 h k := by
    intro d hd
    simp [logbook, show ¬2 ≤ d by omega]
  constructor
  · intro e w i l
    exact e.2 ⟨f,w,i,l⟩ (liveNow _) rfl
  · intro good
    refine ⟨⟨⟨f,h.wind,h.message,h.allowed⟩,liveNow _,rfl⟩,?_⟩
    intro k _ e
    unfold result
    rw [e]
    exact good _ _ k.allowed

theorem after_choice (h : History R) (p : Event Voyage) (b : Bool) :
    Settled logbook 2 h (result p) b ↔ works R p h.plan b := by
  constructor
  · intro fixed w i l
    exact fixed ⟨h.plan,w,i,l⟩ (fun _ _ => rfl)
  · intro good k same
    have eq := same 2 (by decide)
    simp only [logbook, Nat.le_refl, ite_true, Option.some.injEq] at eq
    unfold result
    rw [←eq]
    exact good _ _ k.allowed

theorem distinguish (R : Link) (b : Bool) :
    can R battle b ↔ ∀ i, ¬(R true i ∧ R false i) := by
  constructor
  · rintro ⟨f,h⟩ i ⟨a,c⟩
    have x := h _ _ a
    have y := h _ _ c
    cases k : f i <;> simp [battle,k] at x y <;> grind
  · intro disjoint
    classical
    refine ⟨fun i => if R true i then b else !b,?_⟩
    intro w i hi
    cases w with
    | true => cases b <;> simp [battle,hi]
    | false =>
      have no : ¬ R true i := fun h => disjoint i ⟨h,hi⟩
      cases b <;> simp [battle,no]

def blind : Link := fun _ _ => True
def clear : Link := fun w i => w = i

theorem informative :
    (∀ i, (∃ w, blind w i) ∧ (∃ w, clear w i)) ∧
    (∀ b, ¬can blind battle b) ∧ (∀ b, can clear battle b) ∧
    works blind fair (fun _ => false) false ∧ ¬can clear fair true := by
  refine ⟨fun i => ⟨⟨i,trivial⟩,⟨i,rfl⟩⟩,
    fun b h => (distinguish _ b).mp h true ⟨trivial,trivial⟩,?_,fun _ _ _ => rfl,?_⟩
  · intro b
    apply (distinguish _ b).mpr
    rintro i ⟨e,f⟩
    cases (show true = false from e.trans f.symm)
  · rintro ⟨f,h⟩
    have e := h false false rfl
    simp [fair] at e

def chosen : History clear := ⟨id,true,true,rfl⟩

theorem no_backdating :
    Settled logbook 2 chosen (result battle) true ∧
    ¬∃ v, Accurate (result battle) v ∧ Fixed logbook 1 chosen v ∧ Bivalent v chosen := by
  rw [after_choice, fatalist]
  constructor
  · intro w i e
    change w = i at e
    subst i
    simp [chosen,battle]
  · have plan (b : Bool) : ∃ f, Ensures logbook 1 chosen History.plan (result battle) f b := by
      obtain ⟨f,w⟩ := informative.2.2.1 b
      exact ⟨f, (plan_at_one _ _ _ _).mpr w⟩
    exact (open_iff _ _ _ _).mp (control_opens _ _ _ History.plan _ ⟨plan true,plan false⟩)

def orders (k : History clear) (d : Nat) : Option Bool :=
  if 2 ≤ d then some (k.plan k.message) else none
def foe : History clear := ⟨fun _ => true,false,false,rfl⟩

theorem hidden_policy :
    Together orders 2 chosen foe ∧ ¬ Together logbook 2 chosen foe ∧
    Settled orders 2 chosen (fun k => k.plan k.message) true ∧
    Split orders 2 chosen (result battle) ∧
    ¬∃ v, Accurate (result battle) v ∧ Fixed orders 2 chosen v ∧ Bivalent v chosen := by
  have same : Together orders 2 chosen foe := fun _ _ => rfl
  have branches : Split orders 2 chosen (result battle) :=
    ⟨⟨chosen,Reconstruction.self _ _ _,rfl⟩,⟨foe,same,rfl⟩⟩
  refine ⟨same,?_,?_,branches,?_⟩
  · intro h
    have e : some chosen.plan = some foe.plan := h 2 (by decide)
    cases (show false = true from congrFun (Option.some.inj e) false)
  · intro k past
    have e : some true = some (k.plan k.message) := past 2 (by decide)
    exact Option.some.inj e.symm
  · rw [fatalist]
    exact (open_iff _ _ _ _).mp branches

theorem either_with_same_order (k : History clear) (b : Bool) :
    ∃ j : History clear, Together orders 2 k j ∧ result battle j = b := by
  let a := k.plan k.message
  let w := if b then a else !a
  refine ⟨⟨fun _ => a,w,w,rfl⟩,fun _ _ => rfl,?_⟩
  change decide (a = w) = b
  unfold w
  cases a <;> cases b <;> rfl
end Boundary

/-!
## Related arguments

Does always having been right about tomorrow make tomorrow inevitable, even when a forecast is
publicly on record?
-/

namespace Exchange

open Reconstruction
variable {H S I : Type} {s : Record H S} {t : Nat} {h : H} {p : Event H}

def report (d : Event H) : Standard H := fun k b => d k = b

theorem infallible (d : Event H) :
    Accurate p (report d) ↔ ∀ k, p k = d k :=
  ⟨fun a k => a k _ rfl,fun a k _ e => (a k).trans e⟩

theorem rigid (d : Event H) (a : Accurate p (report d))
    (hard : Decided s t h d) : Decided s t h p :=
  (fatalist s t h p).mp ⟨report d,a,(along_fixed s t h d).mpr hard,(along_laws d).2 h⟩

theorem soft (d : Event H) (a : Accurate p (report d))
    (b : Split s t h p) : ¬Fixed s t h (report d) :=
  fun x => (open_iff s t h p).mp b
    ((fatalist s t h p).mp ⟨report d,a,x,(along_laws d).2 h⟩)

def conditional (s : Record H S) (t : Nat) (h : H)
    (d c p : Event H) := ∀ k, Together s t h k → c k = true → p k = d k

theorem apply_warning {d c : Event H} {b : Bool}
    (hard : Settled s t h d b) (ok : conditional s t h d c p)
    (active : Settled s t h c true) : Settled s t h p b :=
  fun k l => (ok k l (active k l)).trans (hard k l)

-- Fixed public messages have fixed Boolean contents. Guard activity may vary.
def compliant (s : Record H S) (t : Nat) (h : H)
    (guard : I → H → Prop) (message : I → Bool) (p : Event H) :=
  ∀ k, Together s t h k → ∀ i, guard i k → p k = message i
def compatible (s : Record H S) (t : Nat) (h : H)
    (guard : I → H → Prop) (message : I → Bool) :=
  ∀ k, Together s t h k → ∀ i j, guard i k → guard j k → message i = message j

variable {g : I → H → Prop} {d : I → Bool}

theorem possible :
    (∃ p, compliant s t h g d p) ↔ compatible s t h g d := by
  classical
  constructor
  · rintro ⟨p,a⟩ k l i j u v
    exact (a k l i u).symm.trans (a k l j v)
  · intro c
    refine ⟨fun k => decide (∃ i, g i k ∧ d i = true),?_⟩
    intro k l i a
    by_cases e : d i = true
    · exact (decide_eq_true (show ∃ j, g j k ∧ d j = true from ⟨i,a,e⟩)).trans e.symm
    · have no : ¬∃ j, g j k ∧ d j = true :=
        fun ⟨j,b,hj⟩ => e ((c k l i j a b).trans hj)
      simp [no,e]

theorem covers (c : compatible s t h g d) (b : Bool) :
    (∀ p, compliant s t h g d p → Settled s t h p b) ↔
      ∀ k, Together s t h k → ∃ i, g i k ∧ d i = b := by
  classical
  constructor
  · intro forces k l
    obtain ⟨p,a⟩ := possible.mpr c
    have e := forces p a k l
    by_cases active : ∃ i, g i k
    · obtain ⟨i,u⟩ := active
      exact ⟨i,u,(a k l i u).symm.trans e⟩
    · let q : Event H := fun z => if z = k then !b else p z
      have hq : compliant s t h g d q := by
        intro z hz i u
        have ne : z ≠ k := fun eq => active ⟨i,eq ▸ u⟩
        simpa [q,ne] using a z hz i u
      have bad := forces q hq k l
      simp [q] at bad
  · intro cover p a k l
    obtain ⟨i,u,v⟩ := cover k l
    exact (a k l i u).trans v

open Reconstruction.Fleet
abbrev sea := trace Voyage.sail

theorem prior :
    Settled sea 1 actual Voyage.forecast true ∧
    ¬Accurate Voyage.sail (report Voyage.forecast) ∧
    Accurate Voyage.sail (report Voyage.sail) ∧ ¬Fixed sea 1 actual (report Voyage.sail) := by
  refine ⟨fun k l => (l 0 (by decide)).symm,?_,(along_laws _).1,sea_battle.2.2.2.1⟩
  intro ok
  exact Bool.noConfusion (ok ⟨true,false,false⟩ true rfl)

theorem warning :
    conditional sea 1 actual Voyage.forecast Voyage.sail Voyage.sail ∧
    Split sea 1 actual Voyage.sail ∧
    ¬∃ v, Accurate Voyage.sail v ∧ Fixed sea 1 actual v ∧ Bivalent v actual := by
  have b := control_opens _ _ _ _ _ by_order
  exact ⟨fun k l a => a.trans (prior.1 k l).symm,b,
    fun e => (open_iff _ _ _ _).mp b ((fatalist _ _ _ _).mp e)⟩

theorem order :
    Settled sea 2 actual Voyage.sail true ∧
    ¬conditional (trace Voyage.wind) 2 actual Voyage.forecast Voyage.sail Voyage.wind := by
  refine ⟨apply_warning (persists _ _ _ _ _ (by decide) prior.1)
    (fun k l => warning.1 k (earlier _ _ _ (by decide) l)) (fun k l => (l 2 (by decide)).symm),?_⟩
  intro bad
  have h : Together (trace Voyage.wind) 2 actual ⟨true,true,false⟩ := by
    intro i hi
    have u : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases u with rfl|rfl|rfl <;> rfl
  exact Bool.noConfusion (bad _ h rfl)

def danger (v : Voyage) := v.sail || v.wind

theorem nonexclusive :
    conditional (trace danger) 1 actual Voyage.forecast Voyage.sail danger ∧
    Split (trace danger) 1 actual danger ∧
    (∃ v, Together (trace danger) 1 actual v ∧ v.sail = false ∧ danger v = true) ∧
    Settled (trace danger) 2 actual danger true := by
  have ok : conditional (trace danger) 1 actual Voyage.forecast Voyage.sail danger := by
    intro k l a
    have b : k.forecast = true := (l 0 (by decide)).symm
    simp [danger,a,b]
  refine ⟨ok,⟨⟨_,live _ true true,rfl⟩,⟨_,live _ false false,rfl⟩⟩,
    ⟨_,live _ false true,rfl,rfl⟩,?_⟩
  exact apply_warning (d := Voyage.forecast) (c := Voyage.sail)
    (fun _ l => (l 0 (by decide)).symm)
    (fun z l => ok z (earlier _ _ _ (by decide) l)) (fun _ l => (l 2 (by decide)).symm)

def guards (b : Bool) (k : Voyage) := k.sail = b

theorem complement :
    compatible sea 1 actual guards (fun _ => true) ∧
    (∀ b, ¬Box sea 1 actual (guards b)) ∧
    (∀ p, compliant sea 1 actual guards (fun _ => true) p →
      Settled sea 1 actual p true) ∧
    Split sea 1 actual Voyage.sail := by
  have ok : compatible sea 1 actual guards (fun _ => true) := fun _ _ _ _ _ _ => rfl
  refine ⟨ok,?_,(covers ok true).mpr (fun k _ => ⟨k.sail,rfl,rfl⟩),warning.2.1⟩
  intro b all
  have e : (!b) = b := all _ (live _ (!b) true)
  cases b <;> contradiction

theorem collision : ¬∃ p, compliant sea 1 actual (fun (_ : Bool) _ => True) id p :=
  fun h => Bool.noConfusion (possible.mp h actual (self _ _ _) false true trivial trivial)

def logbook (v : Voyage) (_ : Nat) := v.forecast

theorem repeated (t : Nat) :
    (∀ n, n ≤ t → logbook actual n = actual.sail) ∧
    Split logbook t actual Voyage.sail ∧
    ¬Fixed logbook t actual (report Voyage.sail) := by
  have u : Split logbook t actual Voyage.sail :=
    ⟨⟨actual,self _ _ _,rfl⟩,⟨⟨true,false,true⟩,fun _ _ => rfl,rfl⟩⟩
  exact ⟨fun _ _ => rfl,u,soft _ (along_laws _).1 u⟩

end Exchange

end Philosophy.Arguments.SeaBattle
end
