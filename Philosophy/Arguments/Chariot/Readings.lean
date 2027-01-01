module

public import Philosophy.Arguments.Chariot.Reconstruction
import Philosophy.Logic.Paths

/-!
# Nāgasena — The chariot and the self

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Chariot

/-!
## Alternative premises

Can local retention of parts survive complete turnover?
-/

namespace Alternatives
open Reconstruction
variable {R : Type}
def link (a b : R → Bool) := ∃ t, variants a t ∧ variants b t
def path2 (a b : R → Bool) := ∃ mid, link a mid ∧ link mid b

theorem linked (a b : R → Bool) : link a b ↔ ∃ r, a r = b r := by
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨t.1,h.2.trans g.2.symm⟩
  · rintro ⟨r,e⟩
    exact ⟨(r,b r),⟨rfl,e⟩,⟨rfl,rfl⟩⟩

theorem any_ends {i j : R} (ne : i ≠ j) (a b : R → Bool) : path2 a b := by
  classical
  let mid := fun r => if r = i then b r else a r
  exact ⟨mid,(linked ..).mpr ⟨j,by simp [mid,Ne.symm ne]⟩,
    (linked ..).mpr ⟨i,by simp [mid]⟩⟩

theorem turnover :
    path2 (fun _ : R => false) (fun _ => true) ↔ ∃ i j : R, i ≠ j := by
  constructor
  · rintro ⟨mid,h,g⟩
    obtain ⟨i,x⟩ := (linked ..).mp h
    obtain ⟨j,y⟩ := (linked ..).mp g
    exact ⟨i,j,fun e => Bool.false_ne_true (x.trans ((congrArg mid e).trans y))⟩
  · rintro ⟨i,j,h⟩
    exact any_ends h _ _

def changed : Vehicle → Bool
  | .axle => true
  | _ => false

theorem journeys :
    let a := fun _ : Vehicle => false
    let b := fun _ : Vehicle => true
    (∀ v : Vehicle → Bool, ∀ flag, Observable flag (scene v true true)) ∧
    link a changed ∧ link changed b ∧ ¬ link a b := by
  refine ⟨fun v f => (report_iff ..).mpr ((replacements _).1 v),
    (linked ..).mpr ⟨.pole,rfl⟩,(linked ..).mpr ⟨.axle,rfl⟩,?_⟩
  intro h
  obtain ⟨_,e⟩ := (linked ..).mp h
  exact Bool.false_ne_true e

theorem persons : ∀ a b : Aggregate → Bool, path2 a b :=
  any_ends (i:=Aggregate.feeling) (j:=Aggregate.form) (by intro h; cases h)
end Alternatives

/-!
## Boundary case

If every original part goes to just one successor, does that identify one continuing chariot?
-/

namespace Boundary
open Reconstruction

def Exclusive (p : Bool → Prop) := ∃ side, ∀ x, p x ↔ x = side

theorem distinction {D : Type} (evidence : Bool → D) :
    (∃ p, BasedOn evidence p ∧ Exclusive p) ↔ evidence false ≠ evidence true := by
  constructor
  · rintro ⟨p,h,x,hx⟩ same
    have agree := (designation_iff _ _).mp h false true same
    rw [hx,hx] at agree
    cases x <;> simp at agree
  intro ne
  refine ⟨fun x => x = false,⟨fun d => d = evidence false,?_⟩,false,fun _ => Iff.rfl⟩
  intro x
  cases x <;> simp [Ne.symm ne]

def branch {R : Type} (route : R → Bool) (side : Bool) : Situation R :=
  scene (fun r => decide (route r ≠ side)) true true

def retains {R : Type} (route : R → Bool) (side : Bool) :=
  ∃ r, inventory (branch route side) (r,false)

theorem allocation {R : Type} (route : R → Bool) (r : R) (i : Bool) :
    inventory (branch route i) (r,false) ↔ i = route r := by
  cases i <;> cases h : route r <;> simp [inventory,branch,scene,h]

theorem no_duplication {R : Type} (route : R → Bool) :
    ∀ x, ¬ (inventory (branch route false) x ∧ inventory (branch route true) x) := by
  rintro ⟨r,b⟩
  cases a : route r <;> simp [inventory,branch,scene,a]

def splitCase : Vehicle → Bool
  | .pole | .wheels | .ropes | .spokes => false
  | _ => true

theorem two_journeys :
    (∀ i, retains splitCase i ∧ Observable false (branch splitCase i) ∧
      Observable true (branch splitCase i)) ∧
    ¬ ∃ p, BasedOn (fun i => (diagram (branch splitCase i),retains splitCase i)) p ∧
      Exclusive p := by
  have h : ∀ i, retains splitCase i := by
    intro i
    cases i
    · exact ⟨.pole,rfl,rfl⟩
    exact ⟨.axle,rfl,rfl⟩
  refine ⟨fun i => ⟨h i,?_,?_⟩,?_⟩
  · exact (report_iff _ _).mpr ⟨⟨fun _ => rfl,rfl⟩,rfl⟩
  · exact (report_iff _ _).mpr ⟨⟨fun _ => rfl,rfl⟩,rfl⟩
  rw [distinction]
  exact fun ne => ne (Prod.ext rfl (propext (iff_of_true (h false) (h true))))

def heir (r : Vehicle) (route : Vehicle → Bool) (i : Bool) :=
  inventory (branch route i) (r,false)

theorem role_choice (r : Vehicle) (route : Vehicle → Bool) :
    Exclusive (heir r route) ∧ BasedOn (fun i => inventory (branch route i)) (heir r route) :=
  ⟨⟨route r,fun i => allocation route r i⟩,⟨fun inv => inv (r,false),fun _ => Iff.rfl⟩⟩

def exchange : Vehicle → Vehicle
  | .pole => .axle | .axle => .pole | .wheels => .frame | .frame => .wheels
  | .ropes => .yoke | .yoke => .ropes | .spokes => .goad | .goad => .spokes

theorem reversal :
    heir .axle splitCase true ∧ heir .pole splitCase false ∧
    heir .axle (splitCase ∘ exchange) false ∧
    ∀ r, exchange (exchange r) = r ∧ splitCase (exchange r) = !(splitCase r) := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  intro r
  cases r <;> exact ⟨rfl,rfl⟩

theorem no_impartial_choice (choose : (Vehicle → Bool) → Bool)
    (roles : ∀ route, choose (route ∘ exchange) = choose route)
    (sides : ∀ route, choose (fun r => !(route r)) = !(choose route)) : False := by
  have eq : splitCase ∘ exchange = fun r => !(splitCase r) :=
    funext (fun r => (reversal.2.2.2 r).2)
  have h := roles splitCase
  rw [eq,sides] at h
  cases a : choose splitCase <;> simp [a] at h

theorem single_bearer {D : Type} (old : D) (now : Bool → D) (apart : now false ≠ now true) :
    ¬ (∀ i, retains splitCase i → now i = old) := by
  intro both
  exact apart ((both false (two_journeys.1 false).1).trans (both true (two_journeys.1 true).1).symm)

theorem two_assignments :
    (∀ i, Present true (branch splitCase i) .bearer ∧
      ∃ r, inventory (branch splitCase i) (r,false)) ∧
    ∀ old : Bool, ∃ now : Bool → Bool, now false ≠ now true ∧
      ∀ i, now i = old ↔ i = old := by
  refine ⟨fun i => ⟨⟨rfl, fun _ => rfl,rfl⟩,(two_journeys.1 i).1⟩,
    fun _ => ⟨id,by decide,fun _ => Iff.rfl⟩⟩
def Handed (r : Vehicle) (side : Bool) := splitCase r = side

theorem grant_transfers :
    (∀ r, ∃ i, Handed r i ∧ inventory (branch splitCase i) (r,false) ∧
      ∀ j, Handed r j → j = i) ∧
    (∀ i, ∃ r, Handed r i) ∧
    ¬ Exclusive (fun i => ∃ r, Handed r i) := by
  have each : ∀ i, ∃ r, Handed r i := by
    intro i
    cases i
    · exact ⟨.pole,rfl⟩
    exact ⟨.axle,rfl⟩
  refine ⟨fun r => ⟨splitCase r,rfl,(allocation _ _ _).mpr rfl, fun _ h => Eq.symm h⟩,
    each,?_⟩
  rintro ⟨i,h⟩
  have eq := (h (!i)).mp (each _)
  cases i <;> contradiction
end Boundary

/-!
## Related arguments

Does the chariot reply also secure the assignment of an earlier deed’s consequences?
-/

namespace Exchange

open Reconstruction
variable {P X Y : Type}

inductive Chain (next : X → X → Prop) : X → X → Prop
  | first {x y} : next x y → Chain next x y
  | more {x y z} : Chain next x y → next y z → Chain next x z

def caseFor (starts : P → X → Prop) (spread : X → X → Prop)
    (burned : X → Prop) (p : P) :=
  ∃ x z, starts p x ∧ Chain spread x z ∧ burned z

inductive Fire where | lamp | roof | village
  deriving DecidableEq
open Fire

def spreads (x y : Fire) := (x = lamp ∧ y = roof) ∨ (x = roof ∧ y = village)
def leftBurning (p : Bool) (x : Fire) := p = true ∧ x = lamp
def damage (x : Fire) := x = village

theorem lamp_case :
    caseFor leftBurning spreads damage true ∧
    ¬ caseFor leftBurning spreads damage false ∧
    ¬ spreads lamp village ∧ lamp ≠ village := by
  refine ⟨⟨lamp,village,⟨rfl,rfl⟩,
    .more (.first (.inl ⟨rfl,rfl⟩)) (.inr ⟨rfl,rfl⟩),rfl⟩,?_,?_,by simp⟩
  · rintro ⟨_,_,⟨h,_⟩,_⟩
    cases h
  simp [spreads]

-- A literal map keeps the charge on the initiating party.
theorem analogy {starts : P → X → Prop} {spread : X → X → Prop}
    {burned : X → Prop} (f : X → Y) {acts : P → Y → Prop}
    {effects : Y → Y → Prop} {outcome : Y → Prop}
    (begin : ∀ p x, starts p x → acts p (f x))
    (links : ∀ x y, spread x y → effects (f x) (f y))
    (last : ∀ z, burned z → outcome (f z)) (p : P) :
    caseFor starts spread burned p → caseFor acts effects outcome p := by
  rintro ⟨x,z,h,k,m⟩
  refine ⟨f x,f z,begin _ _ h,?_,last _ m⟩
  clear h m
  induction k with
  | first a => exact .first (links _ _ a)
  | more _ b ih => exact .more ih (links _ _ b)

variable {D : Type}
def reaches (starts : P → X → Prop) (spread : X → X → Prop)
    (p : P) (z : X) := ∃ x, starts p x ∧ Chain spread x z

theorem source_and_end {starts : P → X → Prop} {spread : X → X → Prop}
    {burned : X → Prop} (p : P) :
    caseFor starts spread burned p ↔ ∃ z, reaches starts spread p z ∧ burned z := by
  constructor
  · rintro ⟨x,z,h,k,m⟩
    exact ⟨z,⟨x,h,k⟩,m⟩
  rintro ⟨z,⟨x,h,k⟩,m⟩
  exact ⟨x,z,h,k,m⟩

def stream (via : D → X → X → Prop) (x y : X) := ∃ d, via d x y

theorem carries {via : D → X → X → Prop} (d : D) {x y : X}
    (h : Chain (via d) x y) : Chain (stream via) x y :=
  (Logic.Paths.nonempty Chain.rec).mpr
    (Relation.TransGen.mono (fun _ _ edge => ⟨d, edge⟩) x y ((Logic.Paths.nonempty Chain.rec).mp h))

def retains (via : D → X → X → Prop) (burden : D → X → Prop) :=
  ∀ d x y, burden d x → via d x y → burden d y

theorem passage (via : D → X → X → Prop) (burden : D → X → Prop) :
    retains via burden ↔
    ∀ d x y, burden d x → Chain (via d) x y → burden d y := by
  constructor
  · intro step d x y start path
    have steps := (Logic.Paths.nonempty Chain.rec).mp path
    exact Logic.Paths.forward (p := burden d) steps.to_reflTransGen
      (fun u v edge h => step d u v h edge) start
  exact fun all d x y h next => all d x y h (.first next)

def marked (d : Bool) (x y : Fire) :=
  (x = lamp ∧ y = roof ∧ d = true) ∨ (x = roof ∧ y = village ∧ d = false)

theorem same_spread : stream marked = spreads := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_,⟨a,b,_⟩|⟨a,b,_⟩⟩
    · exact .inl ⟨a,b⟩
    exact .inr ⟨a,b⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact ⟨true,.inl ⟨a,b,rfl⟩⟩
  exact ⟨false,.inr ⟨a,b,rfl⟩⟩

def carried (d : Bool) (x : Fire) := d = true ∧ x ≠ village

theorem broken :
    caseFor leftBurning (stream marked) damage true ∧
    reaches leftBurning (stream marked) true village ∧
    retains marked carried ∧ carried true lamp ∧ ¬ carried true village ∧
    ¬ Chain (marked true) lamp village := by
  have rule : retains marked carried := by
    rintro d x y ⟨rfl,_⟩ (⟨_,rfl,_⟩|⟨_,_,k⟩)
    · exact ⟨rfl,by simp⟩
    cases k
  have init : carried true lamp := ⟨rfl,by simp⟩
  have no : ¬ carried true village := fun h => h.2 rfl
  rw [same_spread]
  exact ⟨lamp_case.1,⟨lamp,⟨rfl,rfl⟩,.more (.first (.inl ⟨rfl,rfl⟩))
    (.inr ⟨rfl,rfl⟩)⟩,rule,init,no,fun h => no ((passage ..).mp rule _ _ _ init h)⟩

-- Two affected parties. Only one stands in the selected succession.
abbrev Stage := Fire × Bool
def hit (x y : Stage) := spreads x.1 y.1
def startsAt (p : Bool) (x : Stage) := leftBurning p x.1 ∧ x.2 = true
def endAt (x : Stage) := damage x.1
def route (i : Bool) (x : Fire) : Stage := (x, if x = village then i else true)
def succession (i d : Bool) (x y : Stage) :=
  hit x y ∧ d = true ∧ x = route i x.1 ∧ y = route i y.1

theorem two_routes (i : Bool) :
    Function.Injective (route i) ∧
    caseFor startsAt hit endAt true ∧
    Chain hit (lamp,true) (village,i) := by
  have embed : Function.Injective (route i) := fun _ _ h => congrArg Prod.fst h
  have h (p x) (k : leftBurning p x) : startsAt p (route i x) := by
    refine ⟨k,?_⟩
    simp [route,k.2]
  exact ⟨embed,analogy (route i) h (fun _ _ a => a) (fun _ a => a) true lamp_case.1,
    .more (y := (roof,true)) (.first (.inl ⟨rfl,rfl⟩)) (.inr ⟨rfl,rfl⟩)⟩

def account (i d : Bool) (x : Stage) := d = true ∧ x = route i x.1
def robes (x : Stage) := scene (fun _ : Aggregate => x.2) true true

theorem recipient (i b : Bool) :
    retains (succession i) (account i) ∧ account i true (lamp,true) ∧
    (account i true (village,b) ↔ b = i) ∧
    (Chain (succession i true) (lamp,true) (village,b) ↔ b = i) := by
  have r : retains (succession i) (account i) :=
    fun _ _ _ _ h => ⟨h.2.1,h.2.2.2⟩
  have seed : account i true (lamp,true) := ⟨rfl,rfl⟩
  have last : account i true (village,b) ↔ b = i := by simp [account,route]
  refine ⟨r,seed,last,fun path => last.mp ((passage ..).mp r _ _ _ seed path),?_⟩
  rintro rfl
  exact .more (y := (roof,true))
    (.first ⟨.inl ⟨rfl,rfl⟩,rfl,rfl,rfl⟩) ⟨.inr ⟨rfl,rfl⟩,rfl,rfl,rfl⟩

theorem absent_rule :
    let early := fun (d : Bool) (x : Stage) => d = true ∧ x.1 = lamp
    early true (lamp,true) ∧
    Chain (succession true true) (lamp,true) (village,true) ∧
    ¬ early true (village,true) ∧ ¬ retains (succession true) early := by
  intro early
  have h := (recipient true true).2.2.2.mpr rfl
  have no : ¬ early true (village,true) := fun k => Fire.noConfusion k.2
  exact ⟨⟨rfl,rfl⟩,h,no,fun r => no ((passage ..).mp r _ _ _ ⟨rfl,rfl⟩ h)⟩

theorem robe_test (b : Bool) :
    Observable false (robes (village,b)) ∧ Observable true (robes (village,b)) ∧
    ¬ Extra Aggregate false ∧ Extra Aggregate true ∧
    ¬ BasedOn (fun _ : Bool => (robes (village,b),hit,caseFor startsAt hit endAt true))
      (fun i => account i true (village,b)) := by
  have o := chariot_and_monk.2.1 (fun _ => b)
  refine ⟨o,((two_readings Aggregate.form).1 _).mp o,
    chariot_and_monk.2.2.2.1,chariot_and_monk.2.2.2.2,?_⟩
  intro based
  have flip := ((designation_iff ..).mp based b (!b) rfl).mp
  have bad := (recipient (!b) b).2.2.1.mp (flip ((recipient b b).2.2.1.mpr rfl))
  cases b <;> contradiction

-- Test across all permitted ways of assigning a particular burden.
theorem forced (via : D → X → X → Prop) (d : D) (x y : X) :
    (∀ b, retains via b → b d x → b d y) ↔ x = y ∨ Chain (via d) x y := by
  constructor
  · let least := fun a z => a = d ∧ (x = z ∨ Chain (via a) x z)
    have r : retains via least := by
      rintro a u v ⟨ad,eq|path⟩ step
      · subst u
        exact ⟨ad,.inr (.first step)⟩
      exact ⟨ad,.inr (.more path step)⟩
    exact fun h => (h least r ⟨rfl,.inl rfl⟩).2
  rintro (rfl|path) b rule h
  · exact h
  exact (passage ..).mp rule d _ _ h path

theorem destination (i b : Bool) :
    (∀ policy, retains (succession i) policy →
      policy true (lamp,true) → policy true (village,b)) ↔ b = i := by
  rw [forced,(recipient i b).2.2.2]
  simp

end Exchange

end Philosophy.Arguments.Chariot
end
