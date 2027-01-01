module

public import Std

/-!
# Davidson — Anomalous monism

If a decision causes a movement under a strict law with no mental terms, what makes the
decision itself a physical event?
-/

@[expose] public section
namespace Philosophy.Arguments.AnomalousMonism

namespace Reconstruction

inductive Idiom where
  | mental | physical | other
  deriving DecidableEq
open Idiom

-- Causation relates tokens. A law relates descriptions. A proposed
-- law needs an independent claim to lawhood and no failing instance.
structure Model (E D : Type) where
  causes : E → E → Prop
  fits : D → E → Prop
  language : D → Idiom
  candidate : D → D → Prop

variable {E D : Type}
namespace Model
variable (s : Model E D)

def Names (d : D) (x : E) := s.fits d x ∧ ∀ y, s.fits d y → y = x

def In (k : Idiom) (x : E) := ∃ d, s.language d = k ∧ s.Names d x
def Mental := s.In mental
def Physical := s.In physical

def Strict (d e : D) :=
  s.candidate d e ∧ ∀ x, s.fits d x → ∃ y, s.causes x y ∧ s.fits e y

def Nomological :=
  ∀ x y, s.causes x y → ∃ d e, s.Strict d e ∧ s.fits d x ∧ s.fits e y

def Anomalism :=
  ∀ d e, s.Strict d e → s.language d ≠ mental ∧ s.language e ≠ mental

def Interacts (x : E) :=
  ∃ y, s.Physical y ∧ (s.causes x y ∨ s.causes y x)
def Interaction := ∃ x, s.Mental x ∧ s.Interacts x

-- Separate two bridges. Must every law term be mental or physical?
-- Can a physical kind description be refined to identify this token?
def LawLanguages :=
  ∀ d e, s.Strict d e →
    (s.language d = mental ∨ s.language d = physical) ∧
    (s.language e = mental ∨ s.language e = physical)

def Individuates :=
  ∀ d x, s.language d = physical → s.fits d x → s.Physical x

def Monism := ∀ x, s.Mental x → s.Physical x

theorem endpoints (n : s.Nomological) (a : s.Anomalism)
    (b : s.LawLanguages) (i : s.Individuates) {x y : E} (h : s.causes x y) :
    s.Physical x ∧ s.Physical y := by
  obtain ⟨d,e,law,hx,hy⟩ := n x y h
  have sides := b d e law
  have no := a d e law
  exact ⟨i d x (sides.1.resolve_left no.1) hx, i e y (sides.2.resolve_left no.2) hy⟩

theorem interacting_identity (n : s.Nomological) (a : s.Anomalism)
    (b : s.LawLanguages) (i : s.Individuates) (x : E) (h : s.Interacts x) :
    s.Physical x := by
  obtain ⟨_,_,cx | cx⟩ := h
  · exact (s.endpoints n a b i cx).1
  · exact (s.endpoints n a b i cx).2

theorem token_identity (j : s.Interaction) (n : s.Nomological) (a : s.Anomalism)
    (b : s.LawLanguages) (i : s.Individuates) :
    ∃ x, s.Mental x ∧ s.Physical x := by
  obtain ⟨x, hm, h⟩ := j
  exact ⟨x,hm,s.interacting_identity n a b i x h⟩

-- Under the stated vocabulary assumptions, only causally isolated
-- mental events require any further premise.
def Isolated (x : E) := ∀ y, ¬ s.causes x y ∧ ¬ s.causes y x

theorem remaining_cases (n : s.Nomological) (a : s.Anomalism)
    (b : s.LawLanguages) (i : s.Individuates) :
    s.Monism ↔ ∀ x, s.Mental x → s.Isolated x → s.Physical x := by
  refine ⟨fun h x hx _ => h x hx, ?_⟩
  intro h x hx
  by_cases phys : s.Physical x
  · exact phys
  · exact h x hx (fun _ => ⟨fun c => phys (s.endpoints n a b i c).1,
      fun c => phys (s.endpoints n a b i c).2⟩)

-- Strengthening "under some descriptions" to "under every description"
-- produces the apparent contradiction at the start of Mental Events.
def AllDescriptions :=
  ∀ x y, s.causes x y → ∀ d e, s.fits d x → s.fits e y → s.Strict d e

theorem bad_substitution (j : s.Interaction) (a : s.Anomalism) :
    ¬ s.AllDescriptions := by
  rintro all
  obtain ⟨x, ⟨d,md,fd,_⟩, y, ⟨e,_,fe,_⟩, c | c⟩ := j
  · exact (a d e (all x y c d e fd fe)).1 md
  · exact (a e d (all y x c e d fe fd)).2 md

end Model

-- Two decisions cause two bodily motions. A further thought is
-- causally isolated. A single strict rule has two distinct instances.
inductive Event where
  | decision (index : Bool)
  | motion (index : Bool)
  | stray
  deriving DecidableEq
inductive Description where
  | intent (index : Bool)
  | neural (index : Bool)
  | movement (index : Bool)
  | thought | activation | contraction
  deriving DecidableEq
open Event Description

def causes (x y : Event) := ∃ j, x = decision j ∧ y = motion j

def fits (precise : Bool) : Description → Event → Prop
  | intent j, x => x = decision j
  | neural j, x => precise = true ∧ x = decision j
  | movement j, x => x = motion j
  | thought, x => x = stray
  | activation, x => ∃ j, x = decision j
  | contraction, x => ∃ j, x = motion j

-- If alien is true, the first kind and its refinements belong to a
-- third lawful idiom. The extension of every predicate stays fixed.
def language (alien : Bool) : Description → Idiom
  | intent _ | thought => mental
  | neural _ | activation => if alien then other else physical
  | movement _ | contraction => physical

def world (alien precise : Bool) : Model Event Description :=
  ⟨causes, fits precise, language alien, fun d e => d = activation ∧ e = contraction⟩

theorem motion_physical (a r j : Bool) : (world a r).Physical (motion j) :=
  ⟨movement j, rfl, rfl, fun _ h => h⟩

theorem three_principles (a r : Bool) :
    (world a r).Interaction ∧ (world a r).Nomological ∧ (world a r).Anomalism := by
  refine ⟨⟨decision true, ⟨intent true,rfl,rfl,fun _ h => h⟩,
    motion true, motion_physical a r true, .inl ⟨true,rfl,rfl⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨j,rfl,rfl⟩
    refine ⟨activation,contraction,⟨⟨rfl,rfl⟩,?_⟩,⟨j,rfl⟩,⟨j,rfl⟩⟩
    rintro x ⟨k,rfl⟩
    exact ⟨motion k,⟨k,rfl,rfl⟩,⟨k,rfl⟩⟩
  · rintro d e ⟨⟨rfl,rfl⟩,_⟩
    cases a <;> simp [world, language]

theorem two_languages (r : Bool) : (world false r).LawLanguages := by
  rintro d e ⟨⟨rfl,rfl⟩,_⟩
  exact ⟨.inr rfl, .inr rfl⟩

theorem precise_enough (a : Bool) : (world a true).Individuates := by
  intro d x lang h
  change language a d = physical at lang
  change fits true d x at h
  cases d with
  | intent | thought => cases lang
  | neural j =>
    obtain ⟨_,rfl⟩ := h
    exact ⟨neural j,lang,⟨rfl,rfl⟩,fun _ k => k.2⟩
  | movement j =>
    rw [show x = motion j from h]
    exact motion_physical a true j
  | activation =>
    obtain ⟨j,rfl⟩ := h
    exact ⟨neural j,lang,⟨rfl,rfl⟩,fun _ k => k.2⟩
  | contraction =>
    obtain ⟨j,rfl⟩ := h
    exact motion_physical a true j

theorem partial_only :
    (world false true).Physical (decision true) ∧
    (world false true).Mental stray ∧
    (world false true).Isolated stray ∧ ¬ (world false true).Monism := by
  obtain ⟨_,n,a⟩ := three_principles false true
  have ph := ((world false true).endpoints n a (two_languages true) (precise_enough false)
    (x := decision true) (y := motion true) ⟨true,rfl,rfl⟩).1
  have hm : (world false true).Mental stray := ⟨thought,rfl,rfl,fun _ h => h⟩
  refine ⟨ph,hm,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨_,h,_⟩; cases h
    · rintro ⟨_,_,h⟩; cases h
  · intro h
    obtain ⟨d,lang,fit,_⟩ := h _ hm
    cases d <;> simp [world, language, fits] at lang fit

theorem exact_bridges (a r j : Bool) :
    (world a r).Physical (decision j) ↔ a = false ∧ r = true := by
  constructor
  · rintro ⟨d,lang,fit,unique⟩
    change language a d = physical at lang
    change fits r d (decision j) at fit
    cases d with
    | thought | intent => cases lang
    | neural j =>
      cases a
      · exact ⟨rfl,fit.1⟩
      · cases lang
    | activation =>
      have eq := unique (decision (!j)) ⟨!j,rfl⟩
      cases j <;> cases eq
    | movement | contraction => simp [fits] at fit
  · rintro ⟨rfl,rfl⟩
    exact ⟨neural j,rfl,⟨rfl,rfl⟩,fun _ k => k.2⟩

theorem shared_token_iff (a r : Bool) :
    (∃ x, (world a r).Mental x ∧ (world a r).Physical x) ↔
      a = false ∧ r = true := by
  constructor
  · rintro ⟨x,⟨d,m,h,_⟩,p⟩
    change language a d = mental at m
    change fits r d x at h
    cases d with
    | intent j =>
      rw [show x = decision j from h] at p
      exact (exact_bridges a r j).mp p
    | thought =>
      rw [show x = stray from h] at p
      obtain ⟨k,lang,fit,_⟩ := p
      cases k <;> simp [world,language,fits] at lang fit
    | contraction | movement => cases m
    | activation | neural => cases a <;> cases m
  · intro h
    exact ⟨decision true,⟨intent true,rfl,rfl,fun _ hh => hh⟩,
      (exact_bridges a r true).mpr h⟩

theorem rival_languages :
    (world true true).Interaction ∧ (world true true).Nomological ∧
    (world true true).Anomalism ∧ (world true true).Individuates ∧
    ¬ (world true true).Physical (decision true) ∧
    (world false false).LawLanguages ∧
    ¬ (world false false).Physical (decision true) := by
  obtain ⟨j,n,h⟩ := three_principles true true
  exact ⟨j,n,h,precise_enough true,
    fun ph => Bool.noConfusion ((exact_bridges _ _ _).mp ph).1,
    two_languages false, fun ph => Bool.noConfusion ((exact_bridges _ _ _).mp ph).2⟩

namespace Model
variable (s : Model E D)

-- List a finite event extension. Unique physical names suffice to
-- express it by a finite disjunction of physical descriptions.
theorem finite_disjunction (events : List E) (h : ∀ x ∈ events, s.Physical x) :
    ∃ terms : List D, terms.length = events.length ∧
      (∀ d ∈ terms, s.language d = physical) ∧
      ∀ y, y ∈ events ↔ ∃ d ∈ terms, s.fits d y := by
  induction events with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨d,lang,hit,unique⟩ := h x (by simp)
    obtain ⟨ds,len,languages,cover⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨d :: ds,by simp [len],?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact lang
      · exact languages c hc
    · intro y
      rw [List.mem_cons, cover y]
      constructor
      · rintro (rfl | ⟨c,hc,hy⟩)
        · exact ⟨d,by simp,hit⟩
        · exact ⟨c,by simp [hc],hy⟩
      · rintro ⟨c,hc,hy⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact .inl (unique y hy)
        · exact .inr ⟨c,hc,hy⟩

def ExtensionalLaws := ∀ d e c, s.Strict d c →
  (∀ x, s.fits d x ↔ s.fits e x) → s.Strict e c

end Model

-- Here "thought" classifies both decisions rather than naming the
-- isolated event. The physical classification has the same extension.
def correlated : Model Event Description :=
  { world false true with fits := fun d x =>
      match d with
      | thought => fits true activation x
      | _ => fits true d x }

theorem correlation_without_law :
    correlated.Interaction ∧ correlated.Nomological ∧ correlated.Anomalism ∧
    correlated.Monism ∧
    (∀ x, correlated.fits activation x ↔ correlated.fits thought x) ∧
    correlated.Strict activation contraction ∧
    (∀ x, correlated.fits thought x → ∃ y, correlated.causes x y ∧ correlated.fits contraction y) ∧
    ¬ correlated.Strict thought contraction ∧ ¬ correlated.ExtensionalLaws := by
  have law : correlated.Strict activation contraction := by
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact ⟨motion j,⟨j,rfl,rfl⟩,⟨j,rfl⟩⟩
  have an : correlated.Anomalism := by
    rintro d e ⟨⟨rfl,rfl⟩,_⟩
    exact ⟨by decide,by decide⟩
  have no : ¬ correlated.Strict thought contraction :=
    fun claim => (an _ _ claim).1 rfl
  have named (j : Bool) : correlated.Physical (decision j) :=
    ⟨neural j,rfl,⟨rfl,rfl⟩,fun _ h => h.2⟩
  refine ⟨?_,?_,an,?_,fun _ => Iff.rfl,law,law.2,no,
    fun ext => no (ext activation thought contraction law (fun _ => Iff.rfl))⟩
  · exact ⟨decision true,⟨intent true,rfl,rfl,fun _ h => h⟩, motion true,
      ⟨movement true,rfl,rfl,fun _ h => h⟩,.inl ⟨true,rfl,rfl⟩⟩
  · rintro x y ⟨j,rfl,rfl⟩
    exact ⟨activation,contraction,law,⟨j,rfl⟩,⟨j,rfl⟩⟩
  · rintro x ⟨d,lang,fit,_⟩
    change language false d = mental at lang
    cases d with
    | intent j => exact (show x = decision j from fit).symm ▸ named j
    | thought =>
      obtain ⟨j,rfl⟩ := fit
      exact named j
    | _ => cases lang

end Reconstruction

end Philosophy.Arguments.AnomalousMonism
end
