module

public import Philosophy.Arguments.ChildAtTheWell.Reconstruction

/-!
# Mencius — The child at the well

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ChildAtTheWell

/-!
## Alternative premises

When do repeated reports of silence rule out startle as an explanation of alarm?
-/

namespace Alternatives
open Reconstruction Reconstruction.Ground Reconstruction.Case
variable {R O : Type}
def fit (source : R → O) (has : Ground → Prop) :=
  Alarm evokesAt has well ∧
    ∀ i j, Alarm evokesAt has suddenNoise → source i = source j

theorem occasion (source : R → O) :
    fit source kind ∧
    ((∀ has, fit source has → Sprout cares has) ↔ ∃ i j, source i ≠ source j) := by
  have care : fit source kind :=
    ⟨compassionate_fit.1 well rfl,fun _ _ h => (compassionate_fit.2 suddenNoise rfl h).elim⟩
  refine ⟨care,?_,?_⟩
  · intro h
    apply Classical.byContradiction
    intro bad
    apply surprise_rival.2.2.2
    exact h startled ⟨surprise_rival.2.2.1.1 well rfl,
      fun i j _ => Classical.byContradiction fun e => bad ⟨i,j,e⟩⟩
  · rintro ⟨i,j,ne⟩ has ⟨alarm,checked⟩
    apply control_identifies
    constructor
    · rintro _ rfl
      exact alarm
    · rintro _ rfl h
      exact ne (checked i j h)

theorem duplicate :
    fit (fun _ : Bool => ()) startled ∧
    ¬Sprout cares startled ∧
    (∀ has, fit (@id Bool) has → Sprout cares has) :=
  ⟨⟨surprise_rival.2.2.1.1 well rfl,fun _ _ _ => rfl⟩,
    surprise_rival.2.2.2,(occasion _).2.mpr ⟨false,true,by decide⟩⟩

def directed (audience : Bool) (has : Ground → Prop) :=
  ∃ m, has m ∧ (m = compassion ∨ (audience = true ∧ m = praise))

theorem aid :
    ¬directed true startled ∧ directed true (fun m => m = praise) ∧
    ¬Sprout cares (fun m => m = praise) ∧
    directed false kind ∧ (∀ h, directed false h → Sprout cares h) := by
  refine ⟨?_,⟨praise,rfl,.inr ⟨rfl,rfl⟩⟩,?_,⟨compassion,rfl,.inl rfl⟩,?_⟩
  · rintro ⟨m,rfl,e | ⟨_,e⟩⟩ <;> cases e
  · rintro ⟨m,rfl,e⟩
    cases e
  · rintro h ⟨m,hm,e | ⟨bad,_⟩⟩
    · exact ⟨m,hm,e⟩
    · cases bad

end Alternatives

/-!
## Boundary case

Can a costly choice to protect the child reveal what moved the witness at first sight?
-/

namespace Boundary
open Reconstruction

variable {M : Type}

def shared (a b h : M → Prop) := ∃ m, h m ∧ a m ∧ b m
def separately (a b h : M → Prop) :=
  (∃ m, h m ∧ a m) ∧ (∃ m, h m ∧ b m)

theorem dependence (a b : M → Prop) :
    (∀ h, separately a b h → shared a b h) ↔
    (∀ m, a m → b m) ∨ (∀ m, b m → a m) := by
  constructor
  · intro force
    by_cases first : ∀ m, a m → b m
    · exact Or.inl first
    right
    intro j bj
    apply Classical.byContradiction
    intro nj
    apply first
    intro i ai
    obtain ⟨m,hi,am,bm⟩ := force (fun m => m = i ∨ m = j)
      ⟨⟨i,Or.inl rfl,ai⟩,⟨j,Or.inr rfl,bj⟩⟩
    rcases hi with rfl|rfl
    · exact bm
    exact False.elim (nj am)
  intro h yes obs
  rcases h with ab|ba
  · obtain ⟨m,hm,am⟩ := obs.1
    exact ⟨m,hm,am,ab m am⟩
  obtain ⟨m,hm,bm⟩ := obs.2
  exact ⟨m,hm,ba m bm,bm⟩

inductive Motive where
  | child | bang | rule | guilt | sound | sight | self | shown | blame | forecast
  deriving DecidableEq
open Motive

structure Scene where
  risk : Bool
  own : Bool
  hears : Bool
  sees : Bool
  sudden : Bool
  reported : Bool := false
  predicts : Bool := false

def distress (s : Scene) : Motive → Prop
  | child | self => s.risk
  | bang => s.sudden
  | rule => False
  | guilt => s.risk ∧ s.own
  | sound => s.hears
  | sight | shown => s.risk ∧ s.sees
  | blame => s.risk ∧ s.reported
  | forecast => s.risk ∧ s.predicts

def impulse (s : Scene) : Motive → Prop
  | child | self => s.risk
  | bang => False
  | rule | guilt => s.risk ∧ s.own
  | sound => s.risk ∧ s.hears
  | sight | shown => s.risk ∧ s.sees
  | blame => s.risk ∧ s.reported
  | forecast => s.risk ∧ s.predicts

def response (s : Scene) (m : Motive) := distress s m ∧ impulse s m

def initial : Scene := ⟨true,true,true,true,true,false,false⟩
def passed : Scene := ⟨true,false,true,true,false,false,false⟩
def quiet : Scene := ⟨true,false,false,true,false,false,false⟩
def screen : Scene := ⟨true,false,false,false,false,false,false⟩
def safe : Scene := ⟨false,false,true,true,false,false,false⟩

def just (m : Motive) := fun i => i = m

theorem incidental :
    separately (distress initial) (impulse initial) (fun m => m = bang ∨ m = rule) ∧
    ¬ Alarm response (fun m => m = bang ∨ m = rule) initial ∧
    ¬ Alarm impulse (just bang) initial ∧
    Alarm response (just guilt) initial ∧ ¬ Sprout (just child) (just guilt) := by
  refine ⟨⟨⟨bang,Or.inl rfl,rfl⟩,⟨rule,Or.inr rfl,rfl,rfl⟩⟩,
    ?_,?_,⟨guilt,rfl,⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
  · rintro ⟨m,rfl|rfl,d,i⟩
    · exact i
    exact d
  · rintro ⟨m,rfl,h⟩
    exact h
  rintro ⟨m,rfl,h⟩
  cases h

theorem controls :
    (∀ m, response initial m ↔ m = child ∨ m = guilt ∨ m = sound ∨ m = sight ∨ m = shown ∨ m = self) ∧
    (∀ m, response passed m ↔ m = child ∨ m = sound ∨ m = sight ∨ m = shown ∨ m = self) ∧
    (∀ m, response quiet m ↔ m = child ∨ m = sight ∨ m = shown ∨ m = self) ∧
    (∀ m, response screen m ↔ m = child ∨ m = self) ∧
    (∀ m, distress safe m ↔ m = sound) ∧ (∀ m, ¬ response safe m) := by
  repeat' first | constructor | intro m; cases m <;>
    simp [response,initial,passed,quiet,screen,safe,distress,impulse]

theorem mimic (s : Scene) :
    (distress s child ↔ distress s self) ∧
    (impulse s child ↔ impulse s self) ∧
    (Alarm response (just child) s ↔ Alarm response (just self) s) := by
  refine ⟨Iff.rfl,Iff.rfl,?_⟩
  constructor
  · rintro ⟨m,rfl,h⟩
    exact ⟨self,rfl,h⟩
  rintro ⟨m,rfl,h⟩
  exact ⟨child,rfl,h⟩

def compassion (m : Motive) := m = child ∨ m = shown
def publicWell : Scene := { initial with reported := true }
def still : Scene := { quiet with reported := true, predicts := true }
def excludes (ban : Motive → Prop) (s : Scene) (m : Motive) :=
  response s m ∧ ¬ ban m
def reputation := just blame
def cries := just sound
def anticipated (m : Motive) := cries m ∨ m = forecast

theorem translators :
    Alarm (excludes reputation) (just sound) publicWell ∧
    ¬ Alarm (excludes cries) (just sound) publicWell ∧
    Alarm (excludes cries) (just blame) publicWell ∧
    ¬ Alarm (excludes reputation) (just blame) publicWell ∧
    Alarm (excludes cries) (just forecast) still ∧
    ¬ Alarm (excludes anticipated) (just forecast) still ∧
    Alarm (excludes anticipated) (just blame) still ∧
    Alarm (excludes reputation) (just self) initial ∧
    Alarm (excludes anticipated) (just self) initial := by
  simp [Alarm,just,reputation,cries,anticipated,excludes,publicWell,still,
    initial,quiet,response,distress,impulse]

theorem ox :
    Sprout compassion (just shown) ∧
    ¬ Sprout compassion (just sight) ∧
    Alarm response (just shown) initial ∧
    ¬ Alarm response (just shown) screen ∧
    ∀ s, Alarm response (just shown) s ↔ Alarm response (just sight) s := by
  simp [Sprout,compassion,just,Alarm,response,distress,impulse,initial,screen]

theorem impasse (yes no : Scene → Prop) (live : ∃ h, Fits response yes no h) :
    ¬ Separating response compassion yes no := by
  intro s
  obtain ⟨h,fit,other⟩ := hidden_rival response compassion yes no live (by
    rintro m (rfl|rfl)
    · exact ⟨self,by simp [compassion],fun _ => Iff.rfl⟩
    exact ⟨sight,by simp [compassion],fun _ => Iff.rfl⟩)
  exact other ((identification ..).mpr s h fit)

/-- All burdens are assessed by the bystander. Protecting removes the
danger. Leaving it in place has three potentially separate costs. -/
structure Choice where
  help : Nat
  privateLoss : Nat
  duty : Nat
  concern : Nat

def willing (x : Choice) := x.help ≤ x.privateLoss + x.duty + x.concern
def bounded (k e d : Nat) (x : Choice) :=
  k ≤ x.help ∧ x.privateLoss ≤ e ∧ x.duty ≤ d

theorem margin (k e d : Nat) :
    (∀ x, bounded k e d x → willing x → 0 < x.concern) ↔ e + d < k := by
  constructor
  · intro h
    by_cases lt : e + d < k
    · exact lt
    have p := h ⟨k,e,d,0⟩ ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
      (show k ≤ e + d + 0 from Nat.le_of_not_gt lt)
    exact False.elim ((Nat.lt_irrefl 0) p)
  intro lt x b y
  unfold bounded at b
  unfold willing at y
  omega

theorem challenge :
    willing ⟨5,1,0,5⟩ ∧ ¬ willing ⟨5,1,0,0⟩ ∧
    willing ⟨5,6,0,0⟩ ∧ willing ⟨5,1,5,0⟩ ∧ willing ⟨5,1,4,0⟩ ∧
    ¬ willing ⟨5,1,0,2⟩ ∧
    (∀ k e, willing ⟨k,e,5,0⟩ ↔ willing ⟨k,e,0,5⟩) := by
  simp [willing]

def persists (h : Motive → Prop) (x : Choice) :=
  0 < x.concern → Sprout compassion h

def backed (h : Motive → Prop) :=
  ∃ m, h m ∧ compassion m ∧ response initial m

def record (h : Motive → Prop) (x : Choice) :=
  Alarm response h initial ∧ Alarm response h screen ∧
  ¬ Alarm distress h safe ∧ willing x

theorem witness :
    record (just child) ⟨5,1,0,5⟩ ∧ persists (just child) ⟨5,1,0,5⟩ ∧
    bounded 5 1 0 ⟨5,1,0,5⟩ ∧
    record (just self) ⟨5,1,0,5⟩ ∧ ¬ backed (just self) ∧
    record (just self) ⟨5,1,5,0⟩ ∧ persists (just self) ⟨5,1,5,0⟩ := by
  simp [record,just,Alarm,response,distress,impulse,initial,safe,screen,willing,
    persists,Sprout,compassion,bounded,backed]

theorem return_to_well (k e d : Nat) :
    (∀ h x, record h x → bounded k e d x → persists h x → backed h) ↔
    e + d < k := by
  constructor
  · intro support
    apply (margin ..).mp
    intro x b w
    apply Classical.byContradiction
    intro no
    have obs : record (just self) x := by
      simp [record,just,Alarm,response,distress,impulse,initial,safe,screen,w]
    exact witness.2.2.2.2.1 (support (just self) x obs b (fun h => (no h).elim))
  intro lower h x obs bound keep
  obtain ⟨m,hm,cares⟩ := keep ((margin ..).mpr lower x bound obs.2.2.2)
  refine ⟨m,hm,cares,?_⟩
  rcases cares with rfl|rfl <;> simp [response,distress,impulse,initial]

/-- The value put on avoiding harm to the child may grow after the first
reaction. Only a specified amount of growth can be credited to reflection. -/
def change (h : Motive → Prop) (early growth : Nat) (x : Choice) :=
  (0 < early ↔ Sprout compassion h) ∧ x.concern ≤ early + growth

theorem late_concern (k e d g : Nat) :
    (∀ h a x, record h x → bounded k e d x → change h a g x → backed h) ↔
    e + d + g < k := by
  constructor
  · intro support
    by_cases lt : e + d + g < k
    · exact lt
    let x : Choice := ⟨k,e,d,g⟩
    have w : willing x := Nat.le_of_not_gt lt
    have obs : record (just self) x := by
      simp [record,just,Alarm,response,distress,impulse,initial,safe,screen,w]
    have drift : change (just self) 0 g x := by
      simp [change,Sprout,just,compassion,x]
    exact False.elim (witness.2.2.2.2.1
      (support (just self) 0 x obs ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩ drift))
  intro lower h a x obs b drift
  have w : willing x := obs.2.2.2
  have pos : 0 < a := by
    have cap := drift.2
    unfold bounded at b
    unfold willing at w
    omega
  obtain ⟨m,hm,c⟩ := drift.1.mp pos
  refine ⟨m,hm,c,?_⟩
  rcases c with rfl|rfl <;> simp [response,distress,impulse,initial]

theorem overdetermination :
    ∃ h a x, record h x ∧ bounded 5 1 0 x ∧ change h a 2 x ∧
    backed h ∧ Alarm response (fun m => h m ∧ ¬ compassion m) initial := by
  refine ⟨fun m => m = child ∨ m = self,3,⟨5,1,0,5⟩,?_⟩
  simp [record,Alarm,response,distress,impulse,initial,safe,screen,willing,
    change,Sprout,compassion,bounded,backed,or_and_right,exists_or]
  exact Or.inr ⟨self,⟨rfl,by simp⟩,trivial,trivial⟩

end Boundary

/-!
## Related arguments

If the witness genuinely feels for the child, does that identify a native beginning of
benevolence?
-/

namespace Exchange
open Reconstruction

inductive Source where | nativeRoot | acquired deriving DecidableEq
open Source
structure History where
  openToDanger : Bool
  explicitLesson : Bool
  imitation : Bool
  wornDown : Bool

def trained (informal : Bool) (s : History) :=
  s.explicitLesson = true ∨ (informal = true ∧ s.imitation = true)
def intact (s : History) := s.openToDanger = true ∧ s.wornDown = false

-- Each source produces concern for the child. Only the origin is in question.
def reacts (informal : Bool) (s : History) (m : Source) :=
  intact s ∧ (m = nativeRoot ∨ trained informal s)
def nativeSource (m : Source) := m = nativeRoot
def learned (m : Source) := m = acquired
def present (s : History) := trained true s
def clear (s : History) := intact s ∧ present s
def mute (s : History) := ¬ intact s
def wellChild : History := ⟨true,false,false,false⟩
def home : History := ⟨true,false,true,false⟩
def school : History := ⟨true,true,false,false⟩
def damaged : History := ⟨true,false,false,true⟩

theorem prepared :
    Fits (reacts true) clear mute nativeSource ∧ Fits (reacts true) clear mute learned ∧
    Alarm (reacts true) learned home ∧ ¬Sprout nativeSource learned ∧
    (∀ has, Fits (reacts true) clear mute has → Sprout (fun _ => True) has) := by
  refine ⟨⟨fun _ h => ⟨nativeRoot,rfl,h.1,.inl rfl⟩,?_⟩,
    ⟨fun _ h => ⟨acquired,rfl,h.1,.inr h.2⟩,?_⟩,
    ⟨acquired,rfl,⟨rfl,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩,?_,?_⟩
  · rintro s h ⟨m,_,j,_⟩
    exact h j
  · rintro s h ⟨m,_,j,_⟩
    exact h j
  · rintro ⟨m,(e : m = acquired),(k : m = nativeRoot)⟩
    cases e
    cases k
  · intro has h
    obtain ⟨m,g,_⟩ := h.1 school ⟨⟨rfl,rfl⟩,.inl rfl⟩
    exact ⟨m,g,True.intro⟩

theorem exclusion (a : Bool) (y n : History → Prop)
    (live : ∃ h, Fits (reacts a) y n h) :
    (∀ h, Fits (reacts a) y n h → Sprout nativeSource h) ↔
    ∃ s, y s ∧ ¬trained a s := by
  rw [identification]
  obtain ⟨h,fit⟩ := live
  constructor
  · rintro ⟨s,g,f⟩
    obtain ⟨m,u,d,v⟩ := fit.1 s g
    refine ⟨s,g,fun t => ?_⟩
    have p : nativeSource acquired := f acquired ?_ ⟨d,.inr t⟩
    · cases p
    · intro z nz hz
      exact fit.2 z nz ⟨m,u,hz.1,.inr (hz.2.resolve_left (by intro q; cases q))⟩
  · rintro ⟨s,g,f⟩
    exact ⟨s,g,fun _ _ d => d.2.resolve_right f⟩

def atScene (s : History) (t : History) := s = t

theorem single (a : Bool) (s : History) (ok : intact s) :
    Fits (reacts a) (atScene s) mute nativeSource ∧
    ((∀ h, Fits (reacts a) (atScene s) mute h → Sprout nativeSource h) ↔
      ¬trained a s) := by
  have h : Fits (reacts a) (atScene s) mute nativeSource := by
    constructor
    · rintro y (e : s = y)
      exact ⟨nativeRoot,rfl,e ▸ ok,.inl rfl⟩
    · rintro y n ⟨m,_,k,_⟩
      exact n k
  exact ⟨h,(exclusion a _ _ ⟨_,h⟩).trans (by simp [atScene])⟩

theorem informal :
    (∀ h, Fits (reacts false) (atScene home) mute h → Sprout nativeSource h) ∧
    ¬ (∀ h, Fits (reacts true) (atScene home) mute h → Sprout nativeSource h) ∧
    (∀ h, Fits (reacts true) (atScene wellChild) mute h → Sprout nativeSource h) ∧
    (∀ h, ¬Alarm (reacts true) h damaged) ∧
    Alarm (reacts true) nativeSource wellChild := by
  refine ⟨(single false home ⟨rfl,rfl⟩).2.mpr ?_,?_,(single true wellChild ⟨rfl,rfl⟩).2.mpr ?_,
    ?_,⟨nativeRoot,rfl,⟨rfl,rfl⟩,.inl rfl⟩⟩
  · simp [trained,home]
  · intro h
    exact (single true home ⟨rfl,rfl⟩).2.mp h (.inr ⟨rfl,rfl⟩)
  · simp [trained,wellChild]
  · rintro h ⟨m,_,k,_⟩
    cases k.2

def capable (h : Source → Prop) :=
  ∃ s, Alarm (reacts true) h s

theorem distinction :
    (∀ h, Sprout nativeSource h → capable h) ∧
    capable learned ∧ ¬ Sprout nativeSource learned ∧
    (∀ h, Sprout nativeSource h ↔ Alarm (reacts true) h wellChild) := by
  have t : ∀ h, Sprout nativeSource h ↔ Alarm (reacts true) h wellChild := by
    intro h
    constructor
    · rintro ⟨m,p,g⟩
      exact ⟨m,p,⟨rfl,rfl⟩,.inl g⟩
    · rintro ⟨m,p,_,g⟩
      exact ⟨m,p,g.resolve_right (by simp [trained,wellChild])⟩
  exact ⟨fun h g => ⟨_,(t h).mp g⟩,⟨_,prepared.2.2.1⟩,prepared.2.2.2.1,t⟩

-- First bit marks the ox. Second bit marks direct sight. Equal need is assumed.
abbrev Encounter := Bool × Bool
def seenOx : Encounter := (true,true)
def absentSheep : Encounter := (false,false)
def responds (s : History) (h : Source → Prop) (bySight : Bool) (x : Encounter) :=
  Alarm (reacts true) h s ∧ (if bySight then x.2 = true else x.1 = true)

theorem ruler (s : History) (h : Source → Prop) (active : Alarm (reacts true) h s) :
    (∀ b, responds s h b seenOx ∧ ¬responds s h b absentSheep) ∧
    (∀ b, (responds s h b (false,true) ↔ b = true) ∧
      (responds s h b (true,false) ↔ b = false)) := by
  constructor <;> intro b <;> cases b <;>
    simp [responds,seenOx,absentSheep,active]

def extendBy (species distance : Bool) (x y : Encounter) :=
  (x.1 = y.1 ∨ species = true) ∧ (x.2 = y.2 ∨ distance = true)

theorem spread (species distance : Bool) (seed : Prop) (live : seed) :
    (∀ concern, Develops (extendBy species distance) concern →
      (seed → concern seenOx) → concern absentSheep) ↔
      species = true ∧ distance = true := by
  constructor
  · intro h
    have r := h (extendBy species distance seenOx) (by
      intro x y a b
      constructor
      · exact a.1.elim (fun e => b.1.imp_left e.trans) Or.inr
      · exact a.2.elim (fun e => b.2.imp_left e.trans) Or.inr)
      (fun _ => ⟨.inl rfl,.inl rfl⟩)
    simpa [extendBy,seenOx,absentSheep] using r
  · intro p concern close root
    exact close _ _ (root live) ⟨.inr p.1,.inr p.2⟩

theorem extension_alone :
    (∀ concern, Develops (extendBy true true) concern →
      (Alarm (reacts true) learned home → concern seenOx) → concern absentSheep) ∧
    ¬ Sprout nativeSource learned ∧
    ¬ (∀ concern, Develops (extendBy true false) concern →
      (Alarm (reacts true) nativeSource wellChild → concern seenOx) → concern absentSheep) := by
  refine ⟨(spread _ _ _ prepared.2.2.1).mpr ⟨rfl,rfl⟩,prepared.2.2.2.1,?_⟩
  rw [spread _ _ _ informal.2.2.2.2]
  simp

-- If even an internal tendency needs nurture, that resource may
-- always have accompanied successful instruction on the observed histories.
def nurtured (support : History → Prop) (s : History) (m : Source) :=
  intact s ∧ (if m = nativeRoot then support s else trained true s)

theorem reversal (support : History → Prop) (tested : History → Prop) :
    (∀ s, tested s → (Alarm (nurtured support) nativeSource s ↔
      Alarm (nurtured support) learned s)) ↔
    ∀ s, tested s → intact s → (support s ↔ trained true s) := by
  have one : ∀ s, Alarm (nurtured support) nativeSource s ↔ intact s ∧ support s := by
    simp [Alarm,nurtured,nativeSource]
  have two : ∀ s, Alarm (nurtured support) learned s ↔ intact s ∧ trained true s := by
    simp [Alarm,nurtured,learned]
  simp only [one,two]
  constructor
  · intro h s o g
    simpa [g] using h s o
  · intro h s o
    exact ⟨fun v => ⟨v.1,(h s o v.1).mp v.2⟩,fun v => ⟨v.1,(h s o v.1).mpr v.2⟩⟩

theorem confounded :
    (∀ s, Alarm (nurtured present) nativeSource s ↔ Alarm (nurtured present) learned s) ∧
    ¬ Alarm (nurtured present) nativeSource wellChild ∧
    Alarm (nurtured present) nativeSource school ∧
    Alarm (nurtured (fun _ => True)) nativeSource wellChild ∧
    ¬ Alarm (nurtured (fun _ => True)) learned wellChild := by
  refine ⟨fun s => (reversal present (fun _ => True)).mpr
    (fun _ _ _ => Iff.rfl) s True.intro,?_,?_,?_,?_⟩
  all_goals simp [Alarm,nurtured,nativeSource,learned,present,trained,intact,school,wellChild]
end Exchange

end Philosophy.Arguments.ChildAtTheWell
end
