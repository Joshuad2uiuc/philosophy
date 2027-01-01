module

public import Std
import Philosophy.Logic.Observation.Basic

/-!
# Descartes — The dream argument

Must a dream that matches my present experience count against my knowledge that I am by a fire?
-/

@[expose] public section
namespace Philosophy.Arguments.Dream

namespace Reconstruction

variable {W E F : Type}

-- Evidence fixes appearances. Relevance can also depend on the actual world.
def Live (obs : W → E) (relevant : W → W → Prop) (w v : W) :=
  relevant w v ∧ obs v = obs w

def Settled (obs : W → E) (relevant : W → W → Prop) (p : W → Prop) (w : W) :=
  ∀ v, Live obs relevant w v → p v

def Knows (obs : W → E) (relevant : W → W → Prop) (believes : E → Prop)
    (p : W → Prop) (w : W) :=
  believes (obs w) ∧ p w ∧ Settled obs relevant p w

def AllCases (_ _ : W) := True

variable {obs : W → E} {rel : W → W → Prop} {w : W} {p : W → Prop}

-- The observation may be just as vivid in a dream. Error needs a further premise.
def ErrorDream (obs : W → E) (dream p : W → Prop) (w : W) :=
  ¬dream w ∧ p w ∧ ∃ d, dream d ∧ obs d = obs w ∧ ¬p d

theorem dream_defeat {dream : W → Prop} (pair : ErrorDream obs dream p w)
    (belief : E → Prop) :
    ¬Knows obs AllCases belief p w ∧
    ¬Knows obs AllCases belief (fun v => ¬dream v) w := by
  obtain ⟨_,_,d,asleep,same,error⟩ := pair
  exact ⟨fun h => error (h.2.2 d ⟨trivial,same⟩),
         fun h => h.2.2 d ⟨trivial,same⟩ asleep⟩

theorem defeat_criterion {belief : E → Prop} (yes : belief (obs w)) (actual : p w) :
    ¬Knows obs rel belief p w ↔ ∃ v, rel w v ∧ obs v = obs w ∧ ¬p v := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    exact no ⟨yes,actual,fun v h => Classical.byContradiction fun err =>
      none ⟨v,h.1,h.2,err⟩⟩
  · rintro ⟨v,r,e,err⟩ h
    exact err (h.2.2 v ⟨r,e⟩)

-- A uniform observation-only test must get both yes and no cases right.
def Discriminable (obs : W → E) (p : W → Prop) :=
  ∃ answer : E → Prop, ∀ v, answer (obs v) ↔ p v

theorem test_criterion :
    Discriminable obs p ↔ ∀ x, p x → Settled obs AllCases p x := by
  have flip : Discriminable obs p ↔ Logic.Observation.Descends obs p :=
    ⟨fun ⟨q, h⟩ => ⟨q, fun x => (h x).symm⟩, fun ⟨q, h⟩ => ⟨q, fun x => (h x).symm⟩⟩
  refine (flip.trans (Logic.Observation.descends_iff_preserved obs p)).trans ?_
  exact ⟨fun stable x hx v live => stable x v live.2.symm hx,
    fun settled x v eq hx => settled x hx v ⟨trivial, eq.symm⟩⟩

theorem no_sure_sign {dream : W → Prop} (pair : ErrorDream obs dream p w) :
    ¬Discriminable obs p ∧ ¬Discriminable obs dream := by
  obtain ⟨awake,yes,d,asleep,e,no⟩ := pair
  exact ⟨fun h => no (test_criterion.mp h _ yes d ⟨trivial,e⟩),
    fun h => awake (test_criterion.mp h _ asleep w ⟨trivial,e.symm⟩)⟩

-- Exact comparison of changes to evidence or relevance, uniformly in p.
theorem comparison (old : W → E) (new : W → F) (r s : W → W → Prop) (x : W) :
    (∀ q, Settled old r q x → Settled new s q x) ↔
    (∀ y, Live new s x y → Live old r x y) := by
  exact ⟨fun h => h (Live old r x) (fun _ hy => hy),
    fun sub _ known y hy => known y (sub y hy)⟩

theorem additional_evidence (memory : W → F) :
    Settled (fun x => (obs x, memory x)) rel p w ↔
    ∀ v, rel w v → obs v = obs w → ¬p v → memory v ≠ memory w := by
  constructor
  · intro h v r e no same
    exact no (h v ⟨r,Prod.ext e same⟩)
  · rintro h v ⟨r,e⟩
    exact Classical.byContradiction fun no =>
      h v r (congrArg Prod.fst e) no (congrArg Prod.snd e)

-- Closure under entailment holds for a fixed range of alternatives.
theorem closure {q : W → Prop} (known : Settled obs rel p w) (entails : ∀ v, p v → q v) :
    Settled obs rel q w :=
  fun v h => entails v (known v h)

-- The second hearth is a genuine waking alternative. A false memory can
-- also be added to the dream while leaving present appearances fixed.
inductive Situation where
  | hearth | otherHearth | sleeping | readingInBed

namespace Situation

def dream : Situation → Prop
  | sleeping => True
  | _ => False

def byFire : Situation → Prop
  | hearth | otherHearth => True
  | _ => False

def appearance : Situation → Bool
  | readingInBed => false
  | _ => true

def seesFire (e : Bool) := e = true

def sameSource (x y : Situation) := dream x ↔ dream y

def linked (fakeMemory : Bool) : Situation → Bool
  | sleeping => fakeMemory
  | _ => true

theorem fireplace :
    ErrorDream appearance dream byFire hearth ∧
    ¬Knows appearance AllCases seesFire byFire hearth ∧
    ¬Discriminable appearance byFire := by
  have pair : ErrorDream appearance dream byFire hearth :=
    ⟨id,trivial,sleeping,trivial,rfl,id⟩
  exact ⟨pair,(dream_defeat pair seesFire).1,(no_sure_sign pair).1⟩

-- The rival retains a genuine risk of error about which hearth it is.
theorem relevance_rival :
    Knows appearance sameSource seesFire byFire hearth ∧
    Live appearance sameSource hearth otherHearth ∧
    ¬Knows appearance sameSource seesFire (fun s => s = hearth) hearth ∧
    ¬Knows appearance AllCases seesFire byFire hearth := by
  have other : Live appearance sameSource hearth otherHearth := ⟨Iff.rfl,rfl⟩
  refine ⟨⟨rfl,trivial,?_⟩,other,?_,fireplace.2.1⟩
  · rintro v ⟨r,e⟩
    cases v <;> simp_all [sameSource,dream,appearance,byFire]
  · intro h
    have impossible := h.2.2 _ other
    cases impossible

theorem memory_test (fake : Bool) :
    Knows (fun v => (appearance v,linked fake v)) AllCases
      (fun e => seesFire e.1) byFire hearth ↔ fake = false := by
  constructor
  · intro k
    cases fake with
    | false => rfl
    | true => exact False.elim (k.2.2 sleeping ⟨trivial,rfl⟩)
  · rintro rfl
    refine ⟨rfl,trivial,?_⟩
    rintro v ⟨_,e⟩
    cases v <;> simp_all [appearance,linked,byFire]

-- Change the external circumstances, keeping the experiential duplicate.
-- The sleeper might have dozed off in the chair beside the fire.
def location (inChair : Bool) (s : Situation) :=
  byFire s ∨ (dream s ∧ inChair = true)

theorem dozing (inChair : Bool) :
    (Knows appearance AllCases seesFire (location inChair) hearth ↔ inChair = true) ∧
    ¬Discriminable appearance dream := by
  refine ⟨⟨?_,?_⟩,(no_sure_sign fireplace.1).2⟩
  · intro k
    exact ((k.2.2 sleeping ⟨trivial,rfl⟩).resolve_left id).2
  · intro h
    refine ⟨rfl,Or.inl trivial,?_⟩
    rintro v ⟨_,e⟩
    cases v <;> simp_all [appearance,location,byFire,dream]

-- A subject can settle how things seem without settling whether awake.
theorem appearance_survives :
    Knows appearance AllCases seesFire (fun v => appearance v = true) hearth ∧
    ¬Knows appearance AllCases seesFire (fun v => ¬dream v) hearth :=
  ⟨⟨rfl,rfl,fun _ h => h.2⟩,(dream_defeat fireplace.1 seesFire).2⟩

end Situation
end Reconstruction

end Philosophy.Arguments.Dream
end
