module

public import Philosophy.Arguments.Ressentiment.Reconstruction

/-!
# Nietzsche — Ressentiment and the slave revolt in morality

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Ressentiment

/-!
## Alternative premises

Does the clash about restraint survive preserving social context, and can changed adoption
alone alter its effects?
-/

namespace Alternatives
open Reconstruction Trait

inductive Setting where | peer | outside
open Setting
def portrait : Setting → Trait → Prop
  | peer => fun t => t = restraint
  | outside => fun t => t = force

def erased (t : Trait) := ∃ s, portrait s t

theorem lost_index : praises (lamb erased) restraint ∧ condemns (lamb erased) restraint ∧
    ¬ reversal (lamb erased) admired := by
  have h : erased = fun _ => True := by
    funext t
    apply propext
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    cases t
    · exact ⟨outside,rfl⟩
    · exact ⟨peer,rfl⟩
  rw [h]
  exact distorted

theorem restored : praises (lamb (portrait outside)) restraint ∧
    condemns (lamb (portrait peer)) restraint ∧
    ∀ s t, ¬ (praises (lamb (portrait s)) t ∧ condemns (lamb (portrait s)) t) := by
  refine ⟨lambs.2.1, ⟨(),⟨trivial,id,trivial⟩,rfl⟩, ?_⟩
  rintro s t ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩
  cases s <;> cases t <;> simp [portrait, contrary, lamb] at a b

-- A hypothetical audience for the outside prescription.
inductive Role where | noble | guard | captive
open Role
def crowd (accept : Role → Prop) : Audience Role :=
  ⟨fun i => i ≠ captive,fun _ => True,accept⟩
def need (i : Role) := i = guard
def norm := praises (lamb (portrait outside)) restraint

theorem behavioral (accept : Role → Prop) (i : Role) :
    (strikes (crowd accept) False i ∧ ¬ strikes (crowd accept) norm i) ↔
      i ≠ captive ∧ accept i := by
  rw [effect_iff]
  exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩,fun h => ⟨restored.1,h.1,trivial,h.2⟩⟩

theorem fixed_needs (accept : Role → Prop) :
    (helps (crowd accept) need norm ↔ accept noble ∧ ¬ accept guard) ∧
    (hurts (crowd accept) need norm ↔ accept guard ∧ ¬ accept noble) := by
  rw [helps_iff, hurts_iff]
  have n : norm := restored.1
  simp only [responsive,crowd,need]
  grind [cases Role]

theorem spread : helps (crowd (fun i => i = noble)) need norm ∧
    hurts (crowd (fun i => i = guard)) need norm ∧
    ¬ helps (crowd (fun _ => True)) need norm ∧ ¬ hurts (crowd (fun _ => True)) need norm := by
  simp [fixed_needs]

end Alternatives

/-!
## Boundary case

Does praising one’s restraint and persisting without sanctions reveal assent to a reactive
valuation or show that teaching it changed conduct?
-/

namespace Boundary
open Reconstruction Reconstruction.Trait

structure Agent where
  able : Prop
  inclined : Prop
  honor : Prop
  mercy : Prop
  adopts : Prop

def audience (a : Agent) (peer sanction : Prop) : Audience Unit where
  able _ := a.able
  inclined _ := a.inclined ∧ ¬(sanction ∨ (a.honor ∧ peer) ∨ a.mercy)
  accepts _ := a.adopts

abbrev Origin := History Unit Trait
def lesson (g : Origin) := praises g restraint
def internal (g : Origin) (a : Agent) := lesson g ∧ a.adopts
def still (g : Origin) (a : Agent) (peer sanction : Prop) :=
  ¬ strikes (audience a peer sanction) (lesson g) ()
def commends (g : Origin) (a : Agent) (peer : Prop) :=
  (a.honor ∧ peer) ∨ a.mercy ∨ (lesson g ∧ ¬a.able) ∨ internal g a

def record (g : Origin) (a : Agent) (peer : Prop) :=
  commends g a peer ∧ ∀ sanction, still g a peer sanction

def reactive := lamb admired
def uninjured : Origin := {reactive with injured := fun _ => False}
def weak : Agent := ⟨False,True,False,False,False⟩
def equal : Agent := ⟨True,True,True,False,False⟩
def creditor (assent : Prop) : Agent := ⟨True,True,False,True,assent⟩
def forgets : Agent := ⟨True,False,False,False,False⟩
def pupil : Agent := ⟨True,True,False,False,True⟩

theorem origins :
    lesson reactive ∧ ¬ lesson uninjured ∧
    ¬ exemplary reactive restraint reactive.couldAnswer := by
  refine ⟨lambs.2.1,?_,(origin_undercuts reactive restraint _ (fun _ h => h) lambs.2.1).2⟩
  rintro ⟨_,h,_⟩
  exact h.1

theorem reports :
    record reactive weak True ∧ record uninjured equal True ∧
    record reactive pupil True ∧ internal reactive pupil ∧
    ¬ internal reactive weak ∧ ¬ internal uninjured equal ∧ (∀ s, still uninjured forgets False s) ∧
    ¬ commends uninjured forgets False := by
  simp [record,commends,still,strikes,audience,internal,weak,equal,pupil,forgets,
    origins.1,origins.2.1]

theorem release_peers :
    record uninjured equal True ∧ ¬ still uninjured equal False False ∧
    (∀ g assent peer, record g (creditor assent) peer) ∧
    (∀ assent, internal reactive (creditor assent) ↔ assent) := by
  refine ⟨reports.2.1,?_,?_,?_⟩
  · simp [still,strikes,audience,equal]
  · simp [record,commends,still,strikes,audience,creditor]
  · simp [internal,origins.1,creditor]

def withdraw (a : Agent) := {a with mercy := False}

theorem discriminator (g : Origin) (a : Agent) (able : a.able) (ready : a.inclined) :
    still g (withdraw a) False False ↔ internal g a := by
  simp [still,withdraw,audience,strikes,internal,able,ready]

theorem grant_ends (adopt : Prop) :
    still reactive (creditor adopt) False False ∧
    (still reactive (withdraw (creditor adopt)) False False ↔ adopt) :=
  ⟨(release_peers.2.2.1 _ _ _).2 False,
    (discriminator _ _ True.intro True.intro).trans (release_peers.2.2.2 _)⟩

variable {P : Type} (a : Audience P) (block : P → Prop)

def constrained : Audience P := {a with inclined := fun i => a.inclined i ∧ ¬block i}

theorem dependence (g : Origin) :
    ((∃ need, helps (constrained a block) need (lesson g)) ∧
     (∃ need, hurts (constrained a block) need (lesson g))) ↔
      lesson g ∧ ∃ i, responsive a i ∧ ¬block i := by
  rw [lesson,same_history]
  simp only [responsive,constrained]
  grind

theorem double_removal :
    still reactive (creditor True) False False ∧
    still uninjured (creditor True) False False ∧
    still reactive (withdraw (creditor True)) False False ∧
    ¬ still uninjured (withdraw (creditor True)) False False := by
  refine ⟨(grant_ends True).1,(release_peers.2.2.1 _ _ _).2 False,
    (grant_ends True).2.mpr True.intro,?_⟩
  exact fun h => origins.2.1
    ((discriminator uninjured (creditor True) True.intro True.intro).mp h).1

def transmitted (a : Agent) (send : Prop) :=
  strikes (audience a False False) (lesson reactive ∧ send) ()

theorem fixed_origin :
    ¬ transmitted (creditor True) True ∧
    ¬ transmitted (creditor True) False ∧
    ¬ transmitted (withdraw (creditor True)) True ∧
    transmitted (withdraw (creditor True)) False := by
  simp [transmitted, strikes, audience, creditor, withdraw, origins.1]

theorem no_impact (g : Origin) (need : P → Prop) (all : ∀ i, responsive a i → block i) :
    ¬ helps (constrained a block) need (lesson g) ∧
    ¬ hurts (constrained a block) need (lesson g) := by
  have no : ¬ ∃ i, responsive (constrained a block) i := by
    rintro ⟨i,able,⟨inclined,deny⟩,adopts⟩
    exact deny (all i ⟨able,inclined,adopts⟩)
  exact ⟨fun h => no (((helps_iff _ _ _).mp h).2.1),
    fun h => no (((hurts_iff _ _ _).mp h).2.1)⟩

def mixedDuty (i : Bool) := i = true

theorem two_receivers :
    (∀ i, responsive receivers i) ∧
    ¬ helps receivers mixedDuty (lesson reactive) ∧
    ¬ hurts receivers mixedDuty (lesson reactive) ∧
    helps (constrained receivers (fun i => i = true)) mixedDuty (lesson reactive) ∧
    hurts (constrained receivers (fun i => i = false)) mixedDuty (lesson reactive) ∧
    (∀ need, ¬ helps (constrained receivers (fun _ => True)) need (lesson reactive) ∧
     ¬ hurts (constrained receivers (fun _ => True)) need (lesson reactive)) := by
  have full : ∀ i, responsive receivers i := fun _ => ⟨True.intro,True.intro,True.intro⟩
  obtain ⟨nh,nb⟩ := mixed receivers mixedDuty (lesson reactive) true false
    (full _) (full _) rfl Bool.false_ne_true
  refine ⟨full,nh,nb,?_,?_,fun need => no_impact _ _ _ need (fun _ _ => True.intro)⟩
  · exact (helps_iff _ _ _).mpr ⟨origins.1,⟨false,True.intro,
      ⟨True.intro,Bool.false_ne_true⟩,True.intro⟩,fun _ h => h.2.1.2⟩
  · refine (hurts_iff _ _ _).mpr ⟨origins.1,⟨true,True.intro,
      ⟨True.intro,by decide⟩,True.intro⟩,?_⟩
    rintro (_|_) h
    · exact False.elim (h.2.1.2 rfl)
    · rfl

end Boundary

/-!
## Related arguments

If the ascetic priest redirects resentment toward the sufferer, has the sufferer adopted the
praise of restraint?
-/

namespace Exchange
open Reconstruction Reconstruction.Trait

def origin := lamb admired
def verdict := praises origin restraint
theorem enemy_first :
    reversal origin admired ∧ condemns origin force ∧ verdict ∧
    ¬ exemplary origin restraint origin.couldAnswer := by
  have p : verdict := lambs.2.1
  exact ⟨lambs.1,p,p,(origin_undercuts _ _ _ (fun _ h => h) p).2⟩

-- A trait considered evil and a person blamed for a particular pain
-- are different objects. Test a proposed passage from one to the other.
inductive Person where | adversary | sufferer
open Person

variable {Q P : Type}
def Places (b : Q → Person → Prop) (q : Q) :=
  condemns origin force → b q adversary
def OnlySelf (b : Q → Person → Prop) (q : Q) :=
  b q sufferer ∧ ∀ x, b q x → x = sufferer

theorem distinct_questions (past now : Q) :
    (∃ b : Q → Person → Prop, Places b past ∧ OnlySelf b now) ↔ past ≠ now := by
  constructor
  · rintro ⟨b,e,s⟩ rfl
    cases s.2 _ (e enemy_first.2.1)
  intro ne
  exact ⟨fun q x => (q = past ∧ x = adversary) ∨ (q = now ∧ x = sufferer),
    fun _ => .inl ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩,
    fun _ h => h.elim (fun e => (ne e.1.symm).elim) And.right⟩

-- An outward act can serve defense, discharge, or both. The priest's
-- interpretation directs only the search for someone to blame.
structure Flock (P : Type) where
  able : P → Prop
  seeks : P → Prop
  defense : P → Prop
  trusts : P → Prop

def inward (a : Flock P) (send : Prop) (i : P) :=
  a.seeks i ∧ send ∧ a.trusts i
def outward (a : Flock P) (send : Prop) (i : P) :=
  a.seeks i ∧ ¬ (send ∧ a.trusts i)
def acts (a : Flock P) (send : Prop) (i : P) :=
  a.able i ∧ (a.defense i ∨ outward a send i)

theorem redirect (a : Flock P) (send : Prop) (i : P) :
    ((inward a send i ∨ outward a send i) ↔ a.seeks i) ∧
    ¬ (inward a send i ∧ outward a send i) ∧
    ((acts a False i ∧ ¬ acts a send i) ↔ a.able i ∧ inward a send i ∧ ¬ a.defense i) := by
  unfold acts outward inward
  grind

def readership (a : Flock P) : Audience P :=
  ⟨a.able,fun i => a.defense i ∨ a.seeks i,fun i => a.trusts i ∧ ¬ a.defense i⟩

theorem translated (a : Flock P) (send : Prop) (i : P) :
    strikes (readership a) send i ↔ acts a send i := by
  simp only [strikes,readership,acts,outward]
  grind

def correct (a : Flock P) (need : P → Prop) (send : Prop) (i : P) :=
  acts a send i ↔ need i
def improvesOut (a : Flock P) (need : P → Prop) (send : Prop) :=
  improves (correct a need False) (correct a need send)
def impairsOut (a : Flock P) (need : P → Prop) (send : Prop) :=
  improves (correct a need send) (correct a need False)

theorem judgment (a : Flock P) (need : P → Prop) (send : Prop) :
    (improvesOut a need send ↔ helps (readership a) need send) ∧
    (impairsOut a need send ↔ hurts (readership a) need send) := by
  simp only [improvesOut,impairsOut,helps,hurts,improves,apt,correct,translated]
  simp

-- Packaging the self-accusation with the verdict is a new hypothesis.
theorem packaged (a : Flock P) :
    ((∃ need, improvesOut a need verdict) ∧ (∃ need, impairsOut a need verdict)) ↔
      ∃ i, inward a verdict i ∧ a.able i ∧ ¬ a.defense i := by
  simp only [(judgment _ _ _).1,(judgment _ _ _).2]
  have h := same_history origin restraint (readership a)
  unfold verdict
  rw [h]
  simp only [responsive,readership,inward]
  grind

-- Vary hearing the commendation of restraint and the priest's explanation
-- independently. Endorsement of the former may prohibit even defensive force.
def action (a : Flock P) (assents : P → Prop) (rule story : Prop) (i : P) :=
  acts a story i ∧ ¬ (rule ∧ assents i)

def publicRule (a : Flock P) (assents : P → Prop) : Audience P :=
  ⟨a.able,fun i => a.defense i ∨ a.seeks i,assents⟩

theorem first_alone (a : Flock P) (assents : P → Prop) (send : Prop) (i : P) :
    action a assents send False i ↔ strikes (publicRule a assents) send i := by
  simp [action,acts,outward,strikes,publicRule,and_assoc]

theorem split_messages (a : Flock P) (assents : P → Prop) (send : Prop) (i : P) :
    (action a assents False False i ∧ ¬ action a assents send send i) ↔
    (send ∧ responsive (publicRule a assents) i) ∨
    (inward a send i ∧ a.able i ∧ ¬ a.defense i) := by
  simp only [action,acts,outward,inward,responsive,publicRule]
  grind

theorem discriminate (a : Flock P) (assents : P → Prop) (i : P)
    (can : a.able i) (seeking : a.seeks i) (no : ¬ a.defense i) :
    (¬ action a assents verdict False i ↔ assents i) ∧
    (¬ action a assents False verdict i ↔ a.trusts i) ∧
    (¬ action a assents verdict verdict i ↔ assents i ∨ a.trusts i) := by
  have praise := enemy_first.2.2.1
  simp only [action,acts,outward]
  grind

def sample (protect trust : Prop) : Flock Unit :=
  ⟨fun _ => True,fun _ => True,fun _ => protect,fun _ => trust⟩

theorem competing :
    let pupil := sample False False
    let penitent := sample False True
    (∀ send, action pupil (fun _ => True) send send () ↔
      action penitent (fun _ => False) send send ()) ∧
    ¬ inward pupil verdict () ∧ inward penitent verdict () ∧
    action pupil (fun _ => True) False verdict () ∧
    action penitent (fun _ => False) verdict False () := by
  simp [action,acts,outward,inward,sample,enemy_first.2.2.1]

theorem guard :
    let g := sample True True
    inward g verdict () ∧ action g (fun _ => False) False verdict () ∧
    ¬ action g (fun _ => True) verdict False () ∧
    ¬ (∃ need, impairsOut g need verdict) := by
  simp [sample,inward,action,acts,impairsOut,improves,correct,enemy_first.2.2.1]

theorem protection :
    let g := sample True True
    let need : Unit → Prop := fun _ => True
    hurts (publicRule g (fun _ => True)) need verdict ∧
    ¬ impairsOut g need verdict ∧ ¬ improvesOut g need verdict := by
  simp [hurts_iff,publicRule,sample,responsive,impairsOut,improvesOut,correct,acts,
    improves,enemy_first.2.2.1]

theorem double :
    let a := sample False True
    let yes : Unit → Prop := fun _ => True
    action a yes False False () ∧ ¬ action a yes verdict False () ∧
    ¬ action a yes False verdict () ∧ ¬ action a yes verdict verdict () := by
  simp [sample,action,acts,outward,enemy_first.2.2.1]

-- A previously present impulse may subside. A recipient can remember
-- the attribution after the voice itself has fallen silent.
def remains (a : Flock P) (persists : P → Prop) : Flock P :=
  {a with seeks := fun i => a.seeks i ∧ persists i}

theorem disappears (a : Flock P) (persists : P → Prop) (send : Prop) (i : P) :
    (¬ inward (remains a persists) send i ∧ ¬ outward (remains a persists) send i) ↔
      ¬ a.seeks i ∨ ¬ persists i := by
  simp only [inward,outward,remains]
  grind

def retained (a : Flock P) (persists remembers : P → Prop) (heard : Prop) (i : P) :=
  inward (remains a persists) (heard ∧ remembers i) i

theorem memory (a : Flock P) (p r : P → Prop) (heard : Prop) (i : P) :
    retained a p r heard i ↔ inward a heard i ∧ p i ∧ r i := by
  simp only [retained,remains,inward]
  grind

theorem after (a : Flock P) (p r : P → Prop) (heard : Prop) (i : P)
    (can : a.able i) (seek : a.seeks i) (no : ¬ a.defense i) :
    ¬ acts (remains a p) (heard ∧ r i) i ↔ ¬ p i ∨ retained a p r heard i := by
  simp only [acts,outward,retained,remains,inward]
  grind

def onU (_ : Unit) := True
def offU (_ : Unit) := False
def captive : Flock Unit := ⟨offU,onU,offU,offU⟩

theorem silence :
    let a := sample False True
    a.seeks () ∧ captive.seeks () ∧
    ¬ acts (remains a offU) verdict () ∧ ¬ acts a verdict () ∧ ¬ acts captive verdict () ∧
    ¬ inward (remains a offU) verdict () ∧ ¬ outward (remains a offU) verdict () ∧
    inward a verdict () ∧ outward captive verdict () ∧
    ¬ acts (remains a onU) (verdict ∧ onU ()) () ∧
    acts (remains a onU) (verdict ∧ offU ()) () := by
  simp [remains,sample,captive,onU,offU,acts,outward,inward,enemy_first.2.2.1]

-- A gain in orientation, temporary relief, and additional distress are
-- separate hypotheses. No comparison of their relative magnitudes is imposed.
structure Effects (P : Type) where
  answer : P → Prop
  relief : P → Prop
  burden : P → Prop

inductive Aim where | protection | direction | ease | unburdened
def measure (a : Flock P) (need : P → Prop) (e : Effects P)
    (send : Prop) (x : P × Aim) : Prop :=
  match x.2 with
  | .protection => correct a need send x.1
  | .direction => inward a send x.1 ∧ e.answer x.1
  | .ease => inward a send x.1 ∧ e.relief x.1
  | .unburdened => ¬ (inward a send x.1 ∧ e.burden x.1)

def better (a : Flock P) (need : P → Prop) (e : Effects P) (send : Prop) :=
  improves (measure a need e False) (measure a need e send)

theorem projection (a : Flock P) (need : P → Prop) (e : Effects P) (send : Prop)
    (old : improvesOut a need send) :
    better a need e send ↔ ∀ i, inward a send i → ¬ e.burden i := by
  constructor
  · intro h i
    have u := h.1 (i,.unburdened) (by simp [measure,inward])
    exact fun t b => u ⟨t,b⟩
  intro h
  obtain ⟨k,i,now,before⟩ := old
  refine ⟨?_,(i,.protection),now,before⟩
  rintro ⟨j,goal⟩
  cases goal
  · exact k j
  · simp [measure,inward]
  · simp [measure,inward]
  exact fun _ t => h j t.1 t.2

def mixedCosts := Effects.mk onU onU onU
def relieved := Effects.mk onU onU offU
def worse (a : Flock P) (need : P → Prop) (e : Effects P) (send : Prop) :=
  improves (measure a need e send) (measure a need e False)

theorem conflict :
    let a := sample False True
    improvesOut a offU verdict ∧
    measure a offU mixedCosts verdict ((),.direction) ∧
    measure a offU mixedCosts verdict ((),.ease) ∧
    ¬ measure a offU mixedCosts verdict ((),.unburdened) ∧
    ¬ better a offU mixedCosts verdict ∧ ¬ worse a offU mixedCosts verdict ∧
    better a offU relieved verdict := by
  have good : improvesOut (sample False True) offU verdict := by
    simp [improvesOut,improves,correct,acts,sample,outward,offU,enemy_first.2.2.1]
  refine ⟨good,?_,?_,?_,?_,?_,?_⟩
  · simp [measure,mixedCosts,onU,inward,sample,enemy_first.2.2.1]
  · simp [measure,mixedCosts,onU,inward,sample,enemy_first.2.2.1]
  · simp [measure,mixedCosts,onU,inward,sample,enemy_first.2.2.1]
  · rw [projection _ _ _ _ good]
    simp [mixedCosts,onU,inward,sample,enemy_first.2.2.1]
  · intro h
    have u := h.1 ((),.direction) (by simp [measure,mixedCosts,onU,inward,sample,enemy_first.2.2.1])
    simp [measure,inward] at u
  rw [projection _ _ _ _ good]
  simp [relieved,offU]

-- The messenger's departure may leave either lesson effective.
def persistsAfter (a : Flock P) (assent rememberRule rememberStory : P → Prop) (i : P) :=
  action a assent (verdict ∧ rememberRule i) (verdict ∧ rememberStory i) i

theorem later (a : Flock P) (assent r s : P → Prop) (i : P)
    (able : a.able i) (seeking : a.seeks i) (no : ¬ a.defense i) :
    ¬ persistsAfter a assent r s i ↔ (assent i ∧ r i) ∨ (a.trusts i ∧ s i) := by
  have p := enemy_first.2.2.1
  unfold persistsAfter action acts outward
  grind

def purpose (a : Flock P) (e : Effects P) (other : P → Prop) (send : Prop) (i : P) :=
  other i ∨ (inward a send i ∧ e.answer i)

theorem monopoly (a : Flock P) (e : Effects P) (other : P → Prop) (send : Prop) (i : P) :
    (purpose a e other send i ∧ ¬ purpose a e other False i) ↔
      inward a send i ∧ e.answer i ∧ ¬ other i := by
  simp only [purpose,inward]
  grind

-- A separate source of purpose changes no other outcome or cause of action.
def extended (a : Flock P) (need : P → Prop) (e : Effects P) (other : P → Prop)
    (send : Prop) (x : P × Aim) :=
  (x.2 = Aim.direction ∧ other x.1) ∨ measure a need e send x

def changeOnly (a : Flock P) (need : P → Prop) (e : Effects P) (other : P → Prop) :=
  improves (extended a need e other verdict) (extended a need e other False)

def purposeAndPain := Effects.mk onU offU onU
def reliefAndPain := Effects.mk offU onU onU

theorem alternative :
    let g := sample True True
    let e := purposeAndPain
    (purpose g e offU verdict () ∧ ¬ purpose g e offU False ()) ∧
    ¬ changeOnly g onU e offU ∧ changeOnly g onU e onU ∧
    ¬ purpose g reliefAndPain offU verdict () ∧
    ¬ changeOnly g onU reliefAndPain onU ∧
    acts g verdict () ∧ acts g False () := by
  have p := enemy_first.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp [purpose,purposeAndPain,onU,offU,sample,inward,p]
  · intro h
    have bad := h.1 ((),.direction) (by simp [extended,measure,purposeAndPain,onU,sample,inward,p])
    simp [extended,measure,inward,offU] at bad
  · constructor
    · rintro ⟨i,k⟩
      cases k <;> simp [extended,measure,correct,acts,purposeAndPain,onU,offU,sample,inward]
    exact ⟨((),.unburdened), by simp [extended,measure,inward],
      by simp [extended,measure,purposeAndPain,sample,onU,inward,p]⟩
  · simp [purpose,offU,reliefAndPain]
  · intro h
    have bad := h.1 ((),.ease) (by simp [extended,measure,reliefAndPain,onU,sample,inward,p])
    simp [extended,measure,inward] at bad
  · simp [acts,sample]
  simp [acts,sample]

-- Is the object blamed actually at fault? Keep the interpretation and
-- the recipient fixed while varying where responsibility lies.
def blamed (a : Flock P) (send : Prop) (i : P) (x : Person) :=
  match x with
  | sufferer => inward a send i
  | adversary => outward a send i

theorem identified (a : Flock P) (send : Prop) (i : P) :
    OnlySelf (blamed a send) i ↔ inward a send i := by
  constructor
  · exact fun h => h.1
  intro h
  refine ⟨h,?_⟩
  intro x t
  cases x
  · exact ((redirect a send i).2.1 ⟨h,t⟩).elim
  rfl

def accurate (a : Flock P) (send : Prop) (i : P) (responsible : Person) :=
  ∀ x, blamed a send i x → x = responsible

theorem mistaken :
    let a := sample False True
    OnlySelf (blamed a verdict) () ∧ purpose a purposeAndPain offU verdict () ∧
    ¬ accurate a verdict () adversary ∧ accurate a verdict () sufferer := by
  have p : inward (sample False True) verdict () := by simp [sample,inward,enemy_first.2.2.1]
  have b := (identified _ _ _).2 p
  exact ⟨b,.inr ⟨p,trivial⟩,(fun h => by cases h _ b.1),b.2⟩
end Exchange

end Philosophy.Arguments.Ressentiment
end
