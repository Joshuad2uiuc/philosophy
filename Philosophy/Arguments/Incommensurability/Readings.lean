module

public import Philosophy.Arguments.Incommensurability.Reconstruction

/-!
# Kuhn — Scientific incommensurability

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Incommensurability

/-!
## Alternative premises

Do paraphrases for separate applications guarantee a single reusable manual?
-/

namespace Alternatives
open Reconstruction
variable {A B W X : Type}
def pool (s : W → Lexicon A X) : Lexicon A (W × X) := fun a p => s p.1 a p.2
theorem flatten (s : W → Lexicon A X) (r : Phrase A) (w : W) (x : X) :
    read (pool s) r (w,x) ↔ read (s w) r x := by
  induction r with
  | top | atom => exact Iff.rfl
  | neg _ h => exact not_congr h
  | conj _ _ h k => exact and_congr h k

theorem reusable (s : W → Lexicon A X) (t : W → Lexicon B X) :
    (∃ f, ∀ w, Faithful (s w) (t w) f) ↔
      ∀ a, ∃ fs : List B, ∀ p q, Agree (pool t) fs p q →
        (pool s a p ↔ pool s a q) := by
  rw [← translation_iff]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,?_⟩
    rintro r ⟨w,x⟩
    exact (flatten s r w x).trans ((h w r x).trans (flatten t _ w x).symm)
  · rintro ⟨f,h⟩
    exact ⟨f,fun w r x => (flatten s r w x).symm.trans
      ((h r (w,x)).trans (flatten t _ w x))⟩

inductive Object where | core | novel | outside
open Object
def ancient (w : Bool) : Lexicon Unit Object :=
  fun _ x => x = core ∨ (w = true ∧ x = novel)
def now (_w : Bool) : Lexicon Bool Object :=
  fun b x => x = core ∨ (b = true ∧ x = novel)

theorem separate :
    (∀ w, ∃ f, Faithful (ancient w) (now w) f) ∧
    ¬ ∃ f, ∀ w, Faithful (ancient w) (now w) f := by
  refine ⟨fun w => ⟨fun _ => .atom w, compositional (fun _ _ => Iff.rfl)⟩,?_⟩
  rintro ⟨f,h⟩
  have bad : ancient false () novel :=
    (h false (.atom ()) novel).mpr ((h true (.atom ()) novel).mp (Or.inr ⟨rfl,rfl⟩))
  simp [ancient] at bad

def refined (w : Bool) : Lexicon (Option Bool) Object
  | none => fun _ => w = true
  | some b => now w b
theorem identifiable : ∃ f, ∀ w, Faithful (ancient w) (refined w) f := by
  refine ⟨fun _ => either (.atom (some false)) (.conj (.atom none) (.atom (some true))),
    fun w => compositional ?_⟩
  intro a x
  rw [either_iff]
  cases x <;> cases w <;> simp [ancient,refined,now,Reconstruction.read]
end Alternatives

/-!
## Boundary case

Can a manual preserve an explanatory connection even if no modern substance fits every
experiment?
-/

namespace Boundary
open Reconstruction

/-- The three labels also index three candidate substances. Each
    experiment rules out just its correspondingly indexed candidate. -/
inductive Test where | burn | air | residue
  deriving DecidableEq
open Test
def fits (e c : Test) := e ≠ c

theorem pairs :
    (∀ e f, ∃ c, fits e c ∧ fits f c) ∧ ¬ ∃ c, ∀ e, fits e c := by
  constructor
  · intro e f
    cases e <;> cases f
    all_goals first | exact ⟨burn,by unfold fits; decide⟩ |
      exact ⟨air,by unfold fits; decide⟩ | exact ⟨residue,by unfold fits; decide⟩
  · exact fun ⟨c,h⟩ => h c rfl

/-- These proxies have even the same extension as the old label over
    the observed applications. Each link tests a further hypothesis. -/
def oldLabel : Lexicon Unit Test := fun _ _ => True
def modern : Lexicon Test Test := fun c e => fits e c
def paraphrase (_ : Unit) : Phrase Test := either (.atom burn) (.atom air)

theorem observed :
    (∀ e, read modern (paraphrase ()) e ↔ oldLabel () e) ∧
    ¬ ∃ c, ∀ e, modern c e := by
  refine ⟨fun e => (either_iff _ _ _).trans ?_, pairs.2⟩
  change (e ≠ burn ∨ e ≠ air) ↔ True
  cases e <;> decide

/-- In a controlled retest the emissions hypothesized in combustion
    imply the corresponding uptake by air, and that uptake has an
    implication for residue. These arrows are schematic, not chemistry. -/
abbrev Pattern := Test → Prop
def linked (p : Pattern) := (p burn → p air) ∧ (p air → p residue)
def manual (role : Test → Test) (law : Pattern → Prop) :=
  ∀ data : Test → Pattern, (∀ r, law (data r)) → linked (fun e => data (role e) e)

theorem transfer (role : Test → Test) :
    manual role linked ↔ role burn = role air ∧ role air = role residue := by
  constructor
  · intro pass
    have u := pass (fun r _ => role burn = r) (fun _ => ⟨id,id⟩)
    have v := pass (fun r _ => role air = r) (fun _ => ⟨id,id⟩)
    exact ⟨u.1 rfl,v.2 rfl⟩
  · rintro ⟨h,k⟩ data rules
    change (data (role burn) burn → data (role air) air) ∧
      (data (role air) air → data (role residue) residue)
    rw [h,k]
    exact rules _

theorem empty_role :
    manual (fun _ => burn) linked ∧
    ¬ (∃ c, ∀ e, fits e c) ∧
    (∃ p, linked p ∧ p burn ∧ p residue) ∧
    (∃ p, linked p ∧ ¬p burn ∧ ¬p residue) ∧
    ¬ manual (fun _ => burn) (fun _ => True) ∧ ¬ manual id linked := by
  refine ⟨(transfer _).mpr ⟨rfl,rfl⟩,pairs.2,
    ⟨fun _ => True,⟨id,id⟩,trivial,trivial⟩,
    ⟨fun _ => False,⟨id,id⟩,id,id⟩,?_,?_⟩
  · intro h
    have t := (h (fun _ e => e = burn) (fun _ => trivial)).1 rfl
    contradiction
  · intro h
    exact (by decide : burn ≠ air) ((transfer _).mp h).1
theorem return_check :
    Faithful oldLabel modern paraphrase ∧ ¬ manual id linked ∧
    (∀ data : Test → Pattern, (∀ r, linked (data r)) →
      (∀ r e, data r e ↔ data burn e) → linked (fun e => data (id e) e)) := by
  refine ⟨compositional (fun _ x => (observed.1 x).symm),empty_role.2.2.2.2.2,?_⟩
  intro data rules agree
  exact ⟨fun h => (agree air air).mpr ((rules burn).1 h),
         fun h => (agree residue residue).mpr ((rules burn).2 ((agree air air).mp h))⟩

structure Account (R : Type) where
  gained : R → Prop
  lost : R → Prop
  airWorse : Prop
  acid : Prop

variable {R : Type}
def reading (f : Test → R) (suitable : Prop) (a : Account R) :=
  a.gained (f burn) ∧ a.lost (f burn) ∧
  (a.gained (f air) → a.airWorse) ∧ (suitable → a.lost (f residue) → a.acid)

def predicts (f : Test → R) (suitable : Prop) :=
  ∀ a, reading f suitable a → a.airWorse ∧ (suitable → a.acid)

def sparse (f : Test → R) (suitable : Prop) : Account R :=
  ⟨fun r => r = f burn, fun r => r = f burn,
    f air = f burn, suitable ∧ f residue = f burn⟩

theorem realized (f : Test → R) (suitable : Prop) :
    reading f suitable (sparse f suitable) :=
  ⟨rfl,rfl,id,fun h e => ⟨h,e⟩⟩

theorem role_boundary (f : Test → R) (suitable : Prop) :
    predicts f suitable ↔ f air = f burn ∧ (suitable → f residue = f burn) := by
  constructor
  · intro h
    have t := h _ (realized f suitable)
    exact ⟨t.1,fun s => (t.2 s).2⟩
  · rintro ⟨h,k⟩ a ⟨gas,loss,poorer,acid⟩
    exact ⟨poorer (h.symm ▸ gas),fun s => acid s ((k s).symm ▸ loss)⟩

def splitResidue : Test → Bool
  | residue => true
  | _ => false

theorem limited_sample :
    predicts splitResidue False ∧ ¬ predicts splitResidue True ∧
    (∃ a, reading splitResidue True a ∧ a.airWorse ∧ ¬a.acid) ∧
    (∃ a, reading (fun _ => ()) False a ∧ a.airWorse ∧ ¬a.acid) ∧
    predicts (fun _ => ()) True :=
  ⟨(role_boundary _ _).mpr ⟨rfl,fun h => h.elim⟩,
    fun h => Bool.noConfusion (((role_boundary _ _).mp h).2 trivial),
    ⟨_,realized splitResidue True,rfl,fun h => Bool.noConfusion h.2⟩,
    ⟨_,realized (fun _ => ()) False,rfl,fun h => h.1⟩,
    (role_boundary _ _).mpr ⟨rfl,fun _ => rfl⟩⟩

theorem connected :
    (∀ a, reading splitResidue True a → (a.lost false → a.lost true) →
     a.airWorse ∧ a.acid) ∧
    (∃ a, reading splitResidue True a ∧ (a.lost false → a.lost true) ∧
      a.gained false ∧ ¬ a.gained true) := by
  refine ⟨fun a h k => ⟨h.2.2.1 h.1, h.2.2.2 trivial (k h.2.1)⟩,?_⟩
  exact ⟨⟨fun r => r = false,fun _ => True,True,True⟩,
    ⟨rfl,trivial,fun _ => trivial,fun _ _ => trivial⟩,id,rfl,by decide⟩

/-- A single manual now fixes both the extension of a description and
    the placeholder used in its explanatory inferences. In the primary
    example both descriptions fit every attested occasion, but they
    disagree about one fresh occasion (none). -/
def descriptions : Lexicon Bool (Option Test)
  | _, some _ => True
  | label, none => label = false

def observedUse (f : Test → Bool) :=
  ∀ e, descriptions (f e) (some e)

theorem comparison :
    observedUse splitResidue ∧ observedUse (fun _ => false) ∧
    (∀ e, descriptions (splitResidue e) (some e) ↔ descriptions false (some e)) ∧
    ¬ predicts splitResidue True ∧ predicts (fun _ => false) True ∧
    descriptions (splitResidue burn) none ∧ ¬ descriptions (splitResidue residue) none :=
  ⟨fun _ => trivial,fun _ => trivial,fun _ => Iff.rfl, limited_sample.2.1,
    (role_boundary _ _).mpr ⟨rfl,fun _ => rfl⟩,rfl,fun h => Bool.noConfusion h⟩

theorem codesignation (name : Bool → R)
    (alias : name false = name true) : predicts (name ∘ splitResidue) True :=
  (role_boundary _ _).mpr ⟨rfl,fun _ => alias.symm⟩
end Boundary

/-!
## Related arguments

Can a reader who identifies each experimental use recover the single principle Kuhn's text
invokes?
-/

namespace Exchange
open Reconstruction

/-- The material and direction are fixed in each test. A local effect
means impaired air, acid residue, metal, or improved air, respectively. -/
inductive Test where | enrichAir | stripDonor | enrichOre | stripAir
  deriving DecidableEq
open Test

variable {R : Type}
abbrev Book (R : Type) := R → Test → Prop
abbrev Policy (R : Type) := Book R → Prop

def Laws (name : Test → R) (e : Book R) (result : Test → Prop) :=
  ∀ t, e (name t) t → result t

def Carries (allow : Policy R) (name : Test → R) (fromWord : R) (t : Test) :=
  ∀ e result, allow e → Laws name e result → e fromWord t → result t

theorem boundary (allow : Policy R) (name : Test → R) (a : R) (t : Test) :
    Carries allow name a t ↔ ∀ e, allow e → e a t → e (name t) t := by
  constructor
  · exact fun h e yes => h e (fun j => e (name j) j) yes (fun _ => id)
  exact fun h e result yes law d => law t (h e yes d)

theorem unrestricted (name : Test → R) (a : R) (t : Test) :
    Carries (fun _ => True) name a t ↔ a = name t := by
  rw [boundary]
  exact ⟨fun h => h (fun r _ => a = r) trivial rfl,
    fun h e _ u => h ▸ u⟩

def labels : Test → Bool
  | enrichOre | stripDonor => true
  | _ => false

def losses (e : Book Bool) :=
  (e false stripDonor → e true stripDonor) ∧ (e false stripAir → e true stripAir)
def forward (e : Book Bool) := ∀ t, e false t → e true t
def paired (e : Book Bool) := ∀ t, e false t ↔ e true t

theorem early :
    Carries losses labels false enrichAir ∧ Carries losses labels false stripDonor ∧
    ¬ Carries losses labels false enrichOre ∧
    (∃ e result, losses e ∧ Laws labels e result ∧ e false enrichOre ∧
      result enrichAir ∧ result stripDonor ∧ ¬result enrichOre) := by
  simp only [boundary]
  refine ⟨fun _ _ => id,fun _ k => k.1,?_,?_⟩
  · intro h
    exact Bool.noConfusion (h (fun r t => r = false ∨ t ≠ enrichOre)
      ⟨fun _ => .inr (by decide),fun _ => .inr (by decide)⟩ (.inl rfl) |>.resolve_right
      (fun z => z rfl))
  exact ⟨fun r t => r = false ∨ t ≠ enrichOre, fun t => t ≠ enrichOre,
    ⟨fun _ => .inr (by decide),fun _ => .inr (by decide)⟩,
    fun t d h => by subst t; cases d with
                            | inl z => exact Bool.noConfusion z
                            | inr z => exact z rfl,
    .inl rfl, by decide, by decide,fun h => h rfl⟩

def portable (allow : Policy R) (name : Test → R) := ∀ r t, Carries allow name r t

theorem fixed_start :
    (∀ t, Carries forward labels false t) ∧
    ¬ portable forward labels ∧
    (∃ e, forward e ∧ e true enrichAir ∧ ¬ e false enrichAir) := by
  refine ⟨fun t => (boundary ..).mpr ?_,?_,⟨fun r _ => r = true, fun _ _ => rfl,rfl,by decide⟩⟩
  · intro e k d
    cases t <;> first | exact d | exact k _ d
  · intro h
    have z := (boundary ..).mp (h true enrichAir) (fun r _ => r = true) (fun _ _ => rfl) rfl
    exact Bool.noConfusion z

def focused (e : Book Bool) := ∀ r t, e r t → e (labels t) t

theorem stronger :
    portable focused labels ∧
    (∃ e, focused e ∧ e false enrichAir ∧ ¬e true enrichAir) ∧
    ¬ portable focused (fun _ => true) := by
  have k : focused (fun r t => r = labels t) := fun _ _ _ => rfl
  refine ⟨fun r t => (boundary ..).mpr (fun _ yes => yes r t),
    ⟨_,k,rfl,by decide⟩,?_⟩
  intro h
  have z := (boundary ..).mp (h false enrichAir) _ k rfl
  exact Bool.noConfusion z

def substitutes (allow : Policy R) := ∀ name, portable allow name

theorem replacements (allow : Policy R) :
    substitutes allow ↔ ∀ e, allow e → ∀ a b t, e a t ↔ e b t := by
  constructor
  · intro h e k a b t
    exact ⟨(boundary ..).mp (h (fun _ => b) a t) e k,
      (boundary ..).mp (h (fun _ => a) b t) e k⟩
  exact fun h name a t => (boundary ..).mpr (fun e k => (h e k a (name t) t).mp)

theorem interchangeable :
    substitutes paired ∧
    (∃ e, paired e ∧ e true enrichOre ∧ ¬e true stripAir) ∧
    (∃ e result, paired e ∧ Laws labels e result ∧
      e false stripAir ∧ result stripAir ∧ ¬ result enrichAir) := by
  refine ⟨(replacements ..).mpr ?_,⟨fun _ t => t = enrichOre,fun _ => Iff.rfl,rfl,by decide⟩,
    ⟨fun _ t => t = stripAir,fun t => t = stripAir,fun _ => Iff.rfl, fun _ => id,
      rfl,rfl,by decide⟩⟩
  intro e h a b t
  cases a <;> cases b <;> first | exact Iff.rfl | exact h t | exact (h t).symm

structure Record (R : Type) where
  events : Book R
  effects : Test → Prop

def Fits (d : Record R) (r : R) :=
  d.events r enrichAir ∧ d.events r stripDonor ∧ Laws (fun _ => r) d.events d.effects

def Alone (d : Record R) := ∃ r, Fits d r ∧ ∀ s, Fits d s → s = r

def Stable (d : Record R) :=
  ∀ r s, Fits d r → Fits d s → ∀ t, d.events r t ↔ d.events s t

def Clue (d : Record R) (t : Test) := ∃ r, Fits d r ∧ d.events r t

theorem unique (d : Record R) (h : Alone d) : Stable d := by
  obtain ⟨r,_,one⟩ := h
  intro a b ha hb t
  rw [one _ ha,one _ hb]

theorem possible (d : Record R) (t : Test) :
    Clue d t → d.effects t := by
  rintro ⟨_,h,e⟩
  exact h.2.2 _ e

theorem reuse (d : Record R) :
    (∀ r, Fits d r → ∀ t, d.events r t ↔ Clue d t) ↔ Stable d := by
  constructor
  · intro h a b ha hb t
    exact (h a ha t).trans (h b hb t).symm
  intro h a ha t
  refine ⟨fun e => ⟨a,ha,e⟩,?_⟩
  rintro ⟨b,hb,e⟩
  exact (h b a hb ha t).mp e

def two : Record Bool := ⟨fun r t => t ≠ enrichOre ∨ r = true, fun _ => True⟩
def twins : Record Bool := ⟨fun _ t => t ≠ stripAir, fun _ => True⟩
def single (ore : Prop) : Record Bool :=
  ⟨fun r t => r = true ∧ (t ≠ enrichOre ∨ ore), fun _ => True⟩

theorem both_fit (r : Bool) : Fits two r ∧ Fits twins r :=
  ⟨⟨.inl (by decide),.inl (by decide),fun _ _ => trivial⟩,
    ⟨show enrichAir ≠ stripAir by decide,show stripDonor ≠ stripAir by decide,fun _ _ => trivial⟩⟩

theorem indeterminacy :
    Clue two enrichOre ∧ ¬ two.events false enrichOre ∧ ¬Stable two ∧
    (∀ r, Fits twins r) ∧ ¬Alone twins ∧ Stable twins := by
  have e : two.events true enrichOre := .inr rfl
  have n : ¬two.events false enrichOre := fun h => Bool.noConfusion
    (h.resolve_left (fun z => z rfl))
  refine ⟨⟨_,(both_fit true).1,e⟩,n,fun h =>
    n ((h _ _ (both_fit true).1 (both_fit false).1 _).mp e),
    fun r => (both_fit r).2,?_,fun _ _ _ _ _ => Iff.rfl⟩
  rintro ⟨_,_,one⟩
  exact Bool.noConfusion ((one true (both_fit true).2).trans (one false (both_fit false).2).symm)

theorem one_fit (p : Prop) : Fits (single p) true ∧ Alone (single p) := by
  have k : Fits (single p) true :=
    ⟨⟨rfl,.inl (by decide)⟩,⟨rfl,.inl (by decide)⟩,fun _ _ => trivial⟩
  exact ⟨k,_,k,fun _ h => h.1.1⟩

variable (D : Record R → Prop)

structure Point where
  d : Record R
  allowed : D d
  name : R
  admissible : Fits d name
  test : Test

def theory : Lexicon Bool (Point D)
  | true, x => x.d.events x.name x.test
  | false, x => x.d.effects x.test

def gloss : Lexicon Bool (Point D)
  | true, x => Clue x.d x.test
  | false, x => x.d.effects x.test

theorem manual :
    (∃ f, Faithful (theory D) (gloss D) f) ↔ ∀ d, D d → Stable d := by
  constructor
  · intro h d hd r s hr hs t
    let x : Point D := ⟨d,hd,r,hr,t⟩
    let y : Point D := ⟨d,hd,s,hs,t⟩
    obtain ⟨keys,k⟩ := translation_iff.mp h true
    exact k x y (fun b _ => by cases b <;> exact Iff.rfl)
  intro stable
  refine ⟨fun b => Phrase.atom b,compositional ?_⟩
  intro b x
  cases b
  · exact Iff.rfl
  exact (reuse _).mpr (stable _ x.allowed) _ x.admissible x.test

def effectsOnly : Lexicon (Option Test) (Point D)
  | none, x => x.d.effects x.test
  | some t, x => x.test = t

theorem language :
    (∃ f, Faithful (theory (@Alone Bool)) (gloss Alone) f) ∧
    ¬(∃ f, Faithful (theory (@Alone Bool)) (effectsOnly Alone) f) ∧
    (∃ f, Faithful (theory (@Stable Bool)) (gloss Stable) f) ∧
    ¬ (∃ f, Faithful (theory (R := Bool) (fun _ => True)) (gloss _) f) := by
  refine ⟨(manual _).mpr unique,?_,(manual _).mpr (fun _ h => h),
    fun h => indeterminacy.2.2.1 ((manual _).mp h two trivial)⟩
  let p (j : Prop) : Point (@Alone Bool) :=
    ⟨single j,(one_fit j).2,true,(one_fit j).1,enrichOre⟩
  apply obstruction true (p True) (p False)
  · intro b; cases b <;> exact Iff.rfl
  · exact ⟨rfl,.inr trivial⟩
  exact fun h => h.2.resolve_left (fun k => k rfl)

def projected (d : Record R) : Policy (Subtype (Fits d)) :=
  fun e => e = fun r t => d.events r.val t

theorem connection (d : Record R) :
    substitutes (projected d) ↔ Stable d := by
  rw [replacements]
  constructor
  · exact fun h a b ha hb t => h _ rfl ⟨a,ha⟩ ⟨b,hb⟩ t
  rintro h e rfl a b t
  exact h _ _ a.property b.property t

def fragment (d : Record R) (t : Test) (r : R) :=
  d.events r t ∧ (d.events r t → d.effects t)

def localOne (d : Record R) := ∀ t, ∃ r, fragment d t r ∧ ∀ s, fragment d t s → s = r

def crossed : Record Bool := ⟨fun r t => r = labels t, fun _ => True⟩

theorem no_occupant :
    localOne crossed ∧ (∀ t, fragment crossed t (labels t)) ∧
    Laws labels crossed.events crossed.effects ∧ ¬(∃ r, Fits crossed r) ∧
    Stable crossed ∧ (∀ t, ¬ Clue crossed t) := by
  have none (r : Bool) (h : Fits crossed r) : False :=
    Bool.noConfusion (h.1.symm.trans h.2.1)
  exact ⟨fun t => ⟨labels t,⟨rfl,fun _ => trivial⟩,fun _ h => h.1⟩,
    fun _ => ⟨rfl,fun _ => trivial⟩,fun _ _ => trivial,
    fun ⟨r,h⟩ => none r h,fun r _ h => (none r h).elim,
    fun _ ⟨r,h,_⟩ => none r h⟩

theorem compatible :
    localOne (single True) ∧ Alone (single True) ∧
    (∀ t, fragment (single True) t true) ∧
    substitutes (projected (single True)) ∧
    substitutes (projected twins) ∧ ¬substitutes (projected two) := by
  have allFits (t : Test) : fragment (single True) t true :=
    ⟨⟨rfl,.inr trivial⟩,fun _ => trivial⟩
  exact ⟨fun t => ⟨true,allFits t,fun _ h => h.1.1⟩,(one_fit True).2,allFits,
    (connection _).mpr (unique _ (one_fit True).2),
    (connection _).mpr indeterminacy.2.2.2.2.2,
    fun h => indeterminacy.2.2.1 ((connection _).mp h)⟩

def partialName : Test → Bool
  | enrichOre => false
  | _ => true
def partialReport : Record Bool := ⟨fun r t => r = partialName t,fun _ => True⟩

theorem selected :
    localOne partialReport ∧ Alone partialReport ∧
    fragment partialReport enrichOre false ∧ ¬ Clue partialReport enrichOre ∧
    ¬(∃ r, Fits partialReport r ∧ ∀ t, fragment partialReport t r) := by
  have k (r : Bool) (h : Fits partialReport r) : ¬ partialReport.events r enrichOre :=
    fun z => Bool.noConfusion (h.1.symm.trans z)
  exact ⟨fun t => ⟨partialName t,⟨rfl,fun _ => trivial⟩,fun _ h => h.1⟩,
    ⟨true,⟨rfl,rfl,fun _ _ => trivial⟩,fun _ h => h.1⟩,⟨rfl,fun _ => trivial⟩,
    fun ⟨r,h,z⟩ => k r h z, fun ⟨r,h,g⟩ => k r h (g enrichOre).1⟩

theorem hypothetical :
    (∀ t, fragment crossed t (labels t)) ∧ ¬(∃ r, Fits crossed r) ∧
    (∃ e : Book Unit, (∀ t, e () t) ∧ Laws (fun _ => ()) e crossed.effects ∧
      substitutes (fun b => b = e)) := by
  refine ⟨no_occupant.2.1,no_occupant.2.2.2.1,
    fun _ _ => True,fun _ => trivial,fun _ _ => trivial, (replacements _).mpr ?_⟩
  rintro b rfl _ _ _
  exact Iff.rfl

end Exchange

end Philosophy.Arguments.Incommensurability
end
