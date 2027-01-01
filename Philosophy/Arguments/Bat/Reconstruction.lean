module

public import Std
import Philosophy.Logic.Observation.Value

/-!
# Nagel — What is it like to be a bat?

Does a reader who knows the physics of echolocation still lack a concept of the experience or a
set of abilities?
-/

@[expose] public section
namespace Philosophy.Arguments.Bat

namespace Reconstruction

/- E = episodes, D = publicly available descriptions, F = target values,
C = concept tokens available in principle. A given reader has a repertoire.
Decoding need only work on descriptions that actually occur. -/
variable {E D F C K Z : Type}
abbrev Report (d : E → D) := { x : D // ∃ e, d e = x }
def issued (d : E → D) (e : E) : Report d := ⟨d e, e, rfl⟩

def Determines (d : E → D) (feel : E → F) :=
  ∀ x y, d x = d y → feel x = feel y

def Repertoire (has : C → Prop) (means : C → F) (feel : E → F) :=
  ∀ e, ∃ c, has c ∧ means c = feel e

def Decodes (d : E → D) (feel : E → F) (has : C → Prop) (means : C → F) :=
  ∃ read : Report d → C,
    (∀ r, has (read r)) ∧ ∀ e, means (read (issued d e)) = feel e

theorem decoder_criterion (d : E → D) (feel : E → F) (has : C → Prop) (means : C → F) :
    Decodes d feel has means ↔ Determines d feel ∧ Repertoire has means feel := by
  -- Reports have witnesses. No default concept or experience is assumed.
  have issued_all : Function.Surjective (issued d) := by
    rintro ⟨_, e, rfl⟩
    exact ⟨e, rfl⟩
  have criterion := Logic.Observation.recovers_iff_of_surjective (issued d) feel issued_all
  constructor
  · rintro ⟨read, usable, correct⟩
    have same := criterion.mp ⟨fun r => means (read r), correct⟩
    exact ⟨fun _ _ h => same (Subtype.ext h), fun e => ⟨_, usable _, correct e⟩⟩
  · rintro ⟨determines, words⟩
    obtain ⟨label, correct⟩ := criterion.mpr
      (fun x y e => determines x y (congrArg Subtype.val e))
    have readable (r : Report d) : ∃ c, has c ∧ means c = label r := by
      obtain ⟨e, rfl⟩ := issued_all r
      rw [correct]
      exact words e
    exact ⟨fun r => (readable r).choose, fun r => (readable r).choose_spec.1,
      fun e => (readable (issued d e)).choose_spec.2.trans (correct e)⟩

-- A shared type of point of view, independent of its individual bearer.
def Grounded (has : C → Prop) (means : C → F) (kind : F → K) (adopts : K → Prop) :=
  ∀ c, has c → adopts (kind (means c))

def Rich (has : C → Prop) (means : C → F) (kind : F → K) (adopts : K → Prop) :=
  ∀ f, adopts (kind f) → ∃ c, has c ∧ means c = f

theorem standpoint_barrier {feel : E → F} {has : C → Prop} {means : C → F}
    {kind : F → K} {adopts : K → Prop}
    (g : Grounded has means kind adopts) (e : E) (gap : ¬ adopts (kind (feel e)))
    (d : E → D) : ¬ Decodes d feel has means := by
  intro h
  obtain ⟨c,hc,eq⟩ := ((decoder_criterion _ _ _ _).mp h).2 e
  exact gap (eq ▸ g c hc)

theorem full_access_iff (d : E → D) (feel : E → F) {has : C → Prop} {means : C → F}
    {kind : F → K} {adopts : K → Prop}
    (g : Grounded has means kind adopts) (r : Rich has means kind adopts) :
    Decodes d feel has means ↔ Determines d feel ∧ ∀ e, adopts (kind (feel e)) := by
  refine (decoder_criterion d feel has means).trans ⟨?_, ?_⟩
  · rintro ⟨h, vocabulary⟩
    refine ⟨h, fun e => ?_⟩
    obtain ⟨c,hc,eq⟩ := vocabulary e
    exact eq ▸ g c hc
  · exact fun h => ⟨h.1, fun e => r _ (h.2 e)⟩

-- A public description sufficient for the full target also supports
-- every structural projection if the reader has the structural concepts.
theorem structural_access {d : E → D} {feel : E → F} (h : Determines d feel)
    (project : F → Z) {has : C → Prop} {means : C → Z}
    (usable : Repertoire has means (project ∘ feel)) :
    Decodes d (project ∘ feel) has means :=
  (decoder_criterion _ _ _ _).mpr ⟨fun x y eq => congrArg project (h x y eq), usable⟩

-- A schematic echo discriminates a nearby and a distant return.
inductive Mode where
  | echo | vision
  deriving DecidableEq
inductive RangeBand where
  | near | far
  deriving DecidableEq
inductive Pulse where
  | shortDelay | longDelay
  deriving DecidableEq
open Mode RangeBand Pulse

def distance : Pulse → RangeBand
  | shortDelay => near
  | longDelay => far

-- To give the physicalist as much as possible, stipulate identity
-- between the target's value and the full physical code in this toy case.
abbrev Feature := Mode × RangeBand
def physical (p : Pulse) : Feature := (echo, distance p)
def character : Pulse → Feature := physical
def human (k : Mode) := k = vision
def vivid (adopts : Mode → Prop) (f : Feature) := adopts f.1

theorem honest_vocabulary (adopts : Mode → Prop) :
    Grounded (vivid adopts) id Prod.fst adopts ∧ Rich (vivid adopts) id Prod.fst adopts :=
  ⟨fun _ h => h, fun f h => ⟨f,h,rfl⟩⟩

theorem bat_gap :
    character = physical ∧ Determines physical character ∧
    Decodes physical distance (fun _ => True) id ∧
    (∀ d : Pulse → D, ¬ Decodes d character (vivid human) id) ∧
    Decodes physical character (vivid (fun _ => True)) id := by
  have h : Determines physical character := fun _ _ eq => eq
  refine ⟨rfl, h, ?_, ?_, ?_⟩
  · exact structural_access h Prod.snd (has := fun _ => True) (means := id)
      (fun e => ⟨distance e, True.intro, rfl⟩)
  · exact standpoint_barrier (feel := character) (honest_vocabulary human).1 shortDelay (by
      change ¬ (echo = vision)
      decide)
  · have a := honest_vocabulary (fun _ => True)
    exact (full_access_iff _ _ a.1 a.2).mpr ⟨h, fun _ => True.intro⟩

theorem coarse_fails (has : C → Prop) (means : C → Feature) :
    ¬ Decodes (fun _ : Pulse => echo) character has means := by
  intro h
  have bad := ((decoder_criterion _ _ _ _).mp h).1 shortDelay longDelay rfl
  exact (by decide : near ≠ far) (congrArg Prod.snd bad)

-- Alternative criterion. Indexical presentation is not required for
-- factual identification. Lewis's three capacities are a separate test.
inductive Skill where
  | remember | imagine | recognize
  deriving DecidableEq

def ability (can : Skill → Feature → Prop) (f : Feature) := ∀ skill, can skill f
def novice (s : Skill) (f : Feature) := s = .recognize ∨ human f.1
def trained (_ : Skill) (_ : Feature) := True

theorem ability_contrast :
    Decodes physical character (fun _ => True) id ∧
    ¬ Grounded (fun _ : Feature => True) id Prod.fst human ∧
    (∀ p, novice .recognize (character p)) ∧
    (∀ p, ¬ ability novice (character p)) ∧
    (∀ p, ability trained (character p)) := by
  refine ⟨(decoder_criterion _ _ _ _).mpr
    ⟨fun _ _ h => h, fun e => ⟨character e,True.intro,rfl⟩⟩, ?_,
    fun _ => .inl rfl, ?_, fun _ _ => True.intro⟩
  · intro h
    exact (by decide : echo ≠ vision) (h (echo,near) True.intro)
  · intro p h
    rcases h .imagine with bad | bad
    · cases bad
    · exact (by decide : echo ≠ vision) bad

-- Naming a return from its report and having the skill concerning it
-- come apart in the other direction too, when descriptions are coarse.
theorem ability_without_identification :
    (∀ p, ability trained (character p)) ∧
    ¬ Decodes (fun _ : Pulse => echo) character (fun _ => True) id :=
  ⟨fun _ _ => True.intro, coarse_fails _ _⟩

/- A distinct obstruction, with every label available. The observational
   structure admits alternative interpretations. Can one fixed reader
   recover the target no matter which interpretation is correct? -/
def Compatible (structureOf : F → F → Z) (known : F → Prop) (chart : F → F) :=
  (∀ x y, structureOf (chart x) (chart y) = structureOf x y) ∧
    ∀ x, known x → chart x = x

def Uniform (d : E → D) (feel : E → F) (r : F → F → Z) (known : F → Prop) :=
  ∃ read : Report d → F, ∀ chart, Compatible r known chart →
    ∀ e, read (issued d e) = chart (feel e)

theorem chart_criterion (d : E → D) (feel : E → F) (r : F → F → Z) (known : F → Prop) :
    Uniform d feel r known ↔ Determines d feel ∧
      ∀ chart, Compatible r known chart → ∀ e, chart (feel e) = feel e := by
  have plain : Compatible r known id := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  constructor
  · rintro ⟨read, correct⟩
    have base (e : E) : read (issued d e) = feel e := correct id plain e
    refine ⟨?_, fun chart h e => (correct chart h e).symm.trans (base e)⟩
    intro x y h
    have eq : issued d x = issued d y := Subtype.ext h
    exact (base x).symm.trans ((congrArg read eq).trans (base y))
  · rintro ⟨determines,fixed⟩
    have dec : Decodes d feel (fun _ => True) id :=
      (decoder_criterion _ _ _ _).mpr ⟨determines,fun e => ⟨feel e,True.intro,rfl⟩⟩
    obtain ⟨read,_,correct⟩ := dec
    exact ⟨read,fun chart h e => (correct e).trans (fixed chart h e).symm⟩

-- Two qualities per mode. A report distinguishes the episodes. The
-- qualitative structure reveals modality and sameness, without naming
-- which of the two echo qualities is being presented.
abbrev Quality := Mode × Bool
def similarity (x y : Quality) := (x.1, decide (x = y))
def echoQuality (b : Bool) : Quality := (echo,b)
def exchange : Quality → Quality
  | (echo,b) => (echo,!b)
  | (vision,b) => (vision,b)

theorem calibration (known : Quality → Prop) :
    Uniform id echoQuality similarity known ↔ ∃ b, known (echoQuality b) := by
  rw [chart_criterion]
  constructor
  · rintro ⟨_,fixed⟩
    by_cases available : ∃ b, known (echoQuality b)
    · exact available
    · have preserves : Compatible similarity known exchange := by
        constructor
        · rintro ⟨m,a⟩ ⟨n,b⟩
          cases m <;> cases n <;> cases a <;> cases b <;> rfl
        · rintro ⟨m,b⟩ h
          cases m
          · exact False.elim (available ⟨b,h⟩)
          · rfl
      have bad : (true : Bool) = false := congrArg Prod.snd (fixed exchange preserves false)
      cases bad
  · rintro ⟨a,ha⟩
    refine ⟨fun _ _ h => congrArg echoQuality h,?_⟩
    intro chart h b
    have eq := h.1 (echoQuality b) (echoQuality a)
    rw [h.2 _ ha] at eq
    have fixA := h.2 _ ha
    rcases hc : chart (echoQuality b) with ⟨m,c⟩
    rw [hc] at eq
    have mode : m = echo := congrArg Prod.fst eq
    subst m
    by_cases ba : b = a
    · subst b
      exact hc.symm.trans fixA
    · have ca : c ≠ a := by
        intro hca
        subst c
        simp [similarity,echoQuality,ba] at eq
      have cb : c = b := by
        cases a <;> cases b <;> cases c <;> simp_all
      exact congrArg echoQuality cb

end Reconstruction

end Philosophy.Arguments.Bat
end
