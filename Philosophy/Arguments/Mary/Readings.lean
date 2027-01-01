module

public import Philosophy.Arguments.Mary.Reconstruction

/-!
# Jackson — Mary’s room

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Mary

/-!
## Alternative premises

Can Mary have the experience first and only later identify what others experienced?
-/

namespace Alternatives
open Reconstruction
abbrev OptionCase := Case × Bool
def here : OptionCase := (tomato, true)
def rival : OptionCase := (outsider, false)
def sensation (w : OptionCase) := w.1.own
def answer (w : OptionCase) := targetRed w.1
def phys (w : OptionCase) := w.1.brain
def loose (w : OptionCase) := dossier w.1
def linked (w : OptionCase) := loose w ∧ (answer w ↔ sensation w = w.2)
def seen := After sensation here linked
def identityCase (w : OptionCase) := identityView w.1
def report {R : Type} (f : Bool → R) (w : OptionCase) := f w.2

theorem timing : Learns Case.own tomato room targetRed ∧ linked here ∧
    Complete phys here linked ∧ ¬ Knows seen answer ∧
    ¬ Knows (After Prod.snd here linked) answer := by
  refine ⟨shared_evidence.2.2, ⟨rfl, Iff.rfl⟩, fun _ h => h.1, ?_, ?_⟩
  · exact fun k => Bool.false_ne_true (k rival
      ⟨⟨rfl, ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true (Eq.symm h)).elim⟩⟩, rfl⟩)
  · exact fun k => Bool.false_ne_true (k (inverse, true) ⟨⟨rfl, Iff.rfl⟩, rfl⟩)

theorem channel {R : Type} (f : Bool → R) :
    Learns (report f) here seen answer ↔ f false ≠ f true := by
  constructor
  · intro h eq
    exact Bool.false_ne_true (h.1 rival
      ⟨⟨⟨rfl, ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true (Eq.symm h)).elim⟩⟩, rfl⟩, eq⟩)
  · intro sep
    refine ⟨?_, timing.2.2.2.1⟩
    rintro ⟨x,b⟩ ⟨⟨⟨_, agree⟩, exp⟩, msg⟩
    apply agree.mpr
    cases b
    · exact (sep msg).elim
    · exact exp

theorem unlinked : ¬ Knows (After (report id) here (After sensation here loose)) answer :=
  fun k => Bool.false_ne_true (k (outsider,true) ⟨⟨rfl,rfl⟩,rfl⟩)

theorem still_open :
    Learns (report id) here seen answer ∧
    ¬ DuplicateAgainst phys identityCase answer here ∧
    ¬ Realizable phys identityCase seen answer ∧
    DuplicateAgainst phys linked answer here := by
  have learn := (channel id).mpr Bool.false_ne_true
  have no : ¬ DuplicateAgainst phys identityCase answer here := by
    rintro ⟨w, h, eq, neg⟩
    exact neg (h.2.trans eq)
  have complete : Complete phys here seen := fun w hw => hw.1.1
  refine ⟨learn, no, fun r => no (duplicate_argument complete r learn), ?_⟩
  exact ⟨rival, ⟨rfl, ⟨fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true (Eq.symm h)).elim⟩⟩,
    rfl, Bool.false_ne_true⟩

end Alternatives

/-!
## Boundary case

Does Mary learn that others had this actual quality, or that their experience matched hers?
-/

namespace Boundary
open Reconstruction
abbrev Claim := Case → Prop
def flip (s : Case) : Case := ⟨s.brain,!s.own,!s.others⟩
def neutral (q : Claim) := ∀ s, q s ↔ q (flip s)
def rigid (s : Case) := s.others = tomato.own
def relative (s : Case) := s.own = s.others
def closed (b : Claim) := ∀ s, b s → b (flip s)

theorem after_agreement (b : Claim) :
    Knows (After Case.own tomato b) rigid ↔
    Knows (After Case.own tomato b) relative := by
  constructor
  · intro h s hs
    exact hs.2.trans (h s hs).symm
  · intro h s hs
    exact (h s hs).symm.trans hs.2

theorem language :
    neutral relative ∧ neutral dossier ∧ ¬ neutral rigid := by
  refine ⟨?_,fun _ => Iff.rfl,fun h => Bool.false_ne_true ((h tomato).mp rfl)⟩
  intro s
  simp [relative, flip]

theorem conservation (q b : Claim) (hq : neutral q) (hb : closed b) :
    Knows (After Case.own tomato b) q ↔ Knows b q := by
  constructor
  · intro h s hs
    cases e : s.own with
    | true => exact h s ⟨hs,e⟩
    | false =>
      apply (hq s).mpr
      exact h _ ⟨hb s hs, by simp [flip,e,tomato]⟩
  · exact fun h s hs => h s hs.1

theorem room_result :
    closed room ∧ Learns Case.own tomato room rigid ∧
    Knows room relative ∧ ¬ Learns Case.own tomato room relative := by
  have c : closed room := fun s hs => ⟨hs.1,(language.1 s).mp hs.2⟩
  exact ⟨c,shared_evidence.2.2,fun _ h => h.2,
    fun h => h.2 ((conservation _ _ language.1 c).mp h.1)⟩

def personalOnly (s : Case) := dossier s ∧ rigid s

theorem reverse :
    Complete Case.brain tomato personalOnly ∧ personalOnly tomato ∧
    ¬ closed personalOnly ∧ Knows personalOnly rigid ∧
    Learns Case.own tomato personalOnly relative ∧
    ¬ Learns Case.own tomato personalOnly rigid := by
  have yes : personalOnly tomato := ⟨rfl,rfl⟩
  have prior : Knows personalOnly rigid := fun _ h => h.2
  exact ⟨fun _ h => h.1, yes, fun h => Bool.false_ne_true (h tomato yes).2,
    prior, ⟨(after_agreement _).mp (fun _ h => h.1.2),
    fun h => Bool.false_ne_true (h ⟨true,false,true⟩ ⟨rfl,rfl⟩)⟩,fun h => h.2 prior⟩

theorem skills :
    CanSort (practice true true) ∧ Acquainted (practice true true) ∧
    Knows (After Case.own tomato room) relative ∧
    ¬ Knows (After Case.own tomato dossier) relative :=
  ⟨fun x => by cases x <;> rfl, by simp [Acquainted, practice],
   (after_agreement _).mp room_result.2.1.1,
   fun h => other_minds.2.2.1 ((after_agreement _).mpr h)⟩

def represent (q : Claim) :=
  ∃ f : Bool → Bool → Prop, ∀ s, q s ↔ f s.brain (s.own == s.others)

theorem language_test (q : Claim) : neutral q ↔ represent q := by
  constructor
  · intro h
    refine ⟨fun b m => q ⟨b,true,m⟩, ?_⟩
    rintro ⟨b,a,o⟩
    cases a <;> cases o <;> first | exact Iff.rfl | exact h _
  · rintro ⟨f,h⟩ s
    rw [h s,h (flip s)]
    rcases s with ⟨b,a,o⟩
    cases a <;> cases o <;> exact Iff.rfl

theorem domains :
    represent relative ∧
    ¬ (∃ f : Bool → Prop, ∀ s : Case, relative s ↔ f s.brain) ∧
    SameFact room dossier relative ∧
    ¬ represent rigid := by
  refine ⟨(language_test _).mp language.1, ?_,fun _ h => ⟨fun _ => h.2,fun _ => h.1⟩,
    fun h => language.2.2 ((language_test _).mpr h)⟩
  rintro ⟨f,h⟩
  have wrong : true = false := (h outsider).mpr ((h tomato).mp rfl)
  cases wrong

theorem bridge (possible : Claim) (real : possible tomato) :
    (Realizable Case.brain possible room rigid ↔
      DuplicateAgainst Case.brain possible rigid tomato) ∧
    (Realizable Case.brain possible personalOnly relative ↔
      DuplicateAgainst Case.brain possible relative tomato) :=
  ⟨bridge_cost shared_evidence.2.1 real shared_evidence.1 room_result.2.1,
    bridge_cost reverse.1 real reverse.2.1 reverse.2.2.2.2.1⟩

theorem translation :
    Realizable Case.brain identityView room relative ∧
    ¬ DuplicateAgainst Case.brain identityView relative tomato ∧
    ¬ Realizable Case.brain identityView room rigid ∧
    OldFact identityView room rigid := by
  refine ⟨?_, ?_, old_fact_new_way.2.2.2.2.2.1, old_fact_new_way.2.2.2.1⟩
  · intro s hs
    exact ⟨tomato,⟨rfl,rfl⟩,hs.1.symm,⟨fun _ => hs.2,fun _ => rfl⟩⟩
  · rintro ⟨_,h,_,neg⟩
    exact neg h.1

-- Change only global expressive resources in the decided prior.
theorem access_only :
    ¬ represent rigid ∧ Knows decided rigid ∧
    Realizable Case.brain identityView decided rigid ∧
    ¬ DuplicateAgainst Case.brain identityView rigid tomato ∧
    ¬ Learns Case.own tomato decided rigid := by
  have h : Knows decided rigid := by
    intro s hs
    change s = tomato at hs
    subst s
    rfl
  refine ⟨domains.2.2.2,h,?_,old_fact_new_way.2.2.2.2.2.2,fun hl => hl.2 h⟩
  intro s hs
  change s = tomato at hs
  subst s
  exact ⟨tomato,⟨rfl,rfl⟩,rfl,Iff.rfl⟩

end Boundary

/-!
## Related arguments

Would the possibility Mary rules out also count against materialism restricted to worlds with
nothing alien?
-/

namespace Exchange
open Reconstruction

structure World where
  c : Case
  alien : Bool
def actual : World := ⟨tomato,false⟩
def mixed : World := ⟨inverse,true⟩
def bare : World := ⟨inverse,false⟩
def skeptic : World := ⟨outsider,false⟩
abbrev Domain := World → Prop
def physics (s : World) := s.c.brain
def sample (s : World) := s.c.own
def Y (s : World) := targetRed s.c
def absent (s : World) := s.alien = false
def initial (s : World) := s = actual ∨ s = mixed
def within (W : Domain) (s : World) := W s ∧ absent s
def richer (s : World) := initial s ∨ s = bare
def adverse (W q : Domain) := DuplicateAgainst physics (within W) q actual

theorem before :
    Complete physics actual initial ∧ initial actual ∧
    Learns sample actual initial Y ∧ Learns sample actual initial absent ∧
    (∀ s, initial s → (Y s ↔ absent s)) := by
  refine ⟨?_,Or.inl rfl,?_,?_,?_⟩
  · rintro s (rfl|rfl) <;> rfl
  · refine (learning_iff _ _ _ _).mpr ⟨⟨mixed,Or.inr rfl,Bool.false_ne_true⟩,?_⟩
    rintro s (rfl|rfl) e
    · rfl
    · contradiction
  · refine (learning_iff _ _ _ _).mpr ⟨⟨mixed,Or.inr rfl,Ne.symm Bool.false_ne_true⟩,?_⟩
    rintro s (rfl|rfl) e
    · rfl
    · contradiction
  · rintro s (rfl|rfl) <;> simp [Y,targetRed,absent,mixed,actual,tomato,inverse]

theorem baseline :
    Realizable physics initial initial Y ∧ DuplicateAgainst physics initial Y actual ∧
    ¬adverse initial Y ∧ FixedByPhysics physics (within initial) Y := by
  have real : Realizable physics initial initial Y := fun s h => ⟨s,h,rfl,Iff.rfl⟩
  have yes : ∀ s, within initial s → Y s :=
    fun s h => (before.2.2.2.2 s h.1).mpr h.2
  exact ⟨real,duplicate_argument before.1 real before.2.2.1,
    fun ⟨s,h,_,n⟩ => n (yes s h), fun s t hs ht _ => iff_of_true (yes s hs) (yes t ht)⟩

def removeX (s : World) : World := ⟨s.c,false⟩
def independent (W : Domain) := ∀ s, W s → W (removeX s)
def positive (q : Domain) := ∀ s, q (removeX s) → q s

theorem lewis (W q : Domain) (free : independent W) (pos : positive q)
    (d : DuplicateAgainst physics W q actual) : adverse W q := by
  obtain ⟨s,h,p,n⟩ := d
  exact ⟨removeX s,⟨free s h,rfl⟩,p,fun y => n (pos s y)⟩

theorem jackson (W b q : Domain) (free : independent W) (pos : positive q)
    (h : Complete physics actual b) (lift : Realizable physics W b q)
    (new : Learns sample actual b q) : adverse W q :=
  lewis W q free pos (duplicate_argument h lift new)

theorem expanded :
    independent richer ∧ positive Y ∧ Realizable physics richer initial Y ∧
    adverse richer Y ∧ ¬FixedByPhysics physics (within richer) Y := by
  have free : independent richer := by
    rintro s ((rfl|rfl)|rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr rfl
    · exact Or.inr rfl
  have pos : positive Y := fun _ => id
  have lift : Realizable physics richer initial Y :=
    fun s h => ⟨s,Or.inl h,rfl,Iff.rfl⟩
  have bad := jackson _ _ _ free pos before.1 lift before.2.2.1
  refine ⟨free,pos,lift,bad,?_⟩
  intro fixed
  obtain ⟨s,h,p,n⟩ := bad
  exact n ((fixed s actual h ⟨Or.inl before.2.1,rfl⟩ p).mpr rfl)

theorem absence :
    ¬positive absent ∧ Realizable physics richer initial absent ∧
    DuplicateAgainst physics richer absent actual ∧ ¬adverse richer absent := by
  exact ⟨fun h => Bool.false_ne_true (h mixed rfl).symm,
    fun s hs => ⟨s,Or.inl hs,rfl,Iff.rfl⟩,
    ⟨mixed,Or.inl (Or.inr rfl),rfl,Ne.symm Bool.false_ne_true⟩, fun ⟨_,h,_,n⟩ => n h.2⟩

def broader (s : World) := initial s ∨ s = skeptic
def doubts := After sample actual broader
def align (s : World) := s.c.own == s.c.others
def recognize (s : World) (b : Bool) := b == sample s
def nameSample (s : World) := sample s = physics s

theorem histories :
    (∀ s, doubts s ↔ After sample actual initial s ∨ s = skeptic) ∧
    ¬Learns sample actual broader Y ∧
    Learns sample actual broader nameSample ∧
    Learns align actual doubts Y ∧
    (∀ s, After align actual doubts s ↔ After sample actual initial s) ∧
    (∀ s, doubts s → ∀ b, recognize s b = recognize actual b) := by
  have h : ∀ s, doubts s ↔ After sample actual initial s ∨ s = skeptic := by
    intro s
    unfold doubts After broader
    constructor
    · rintro ⟨p|rfl,e⟩
      · exact Or.inl ⟨p,e⟩
      · exact Or.inr rfl
    rintro (⟨p,e⟩|rfl)
    · exact ⟨Or.inl p,e⟩
    · exact ⟨Or.inr rfl,rfl⟩
  have k : ∀ s, After align actual doubts s ↔ After sample actual initial s := by
    intro s
    constructor
    · rintro ⟨hs,e⟩
      rcases (h s).mp hs with p|rfl
      · exact p
      · contradiction
    intro p
    refine ⟨(h _).mpr (Or.inl p),?_⟩
    rcases p with ⟨rfl|rfl,e⟩
    · rfl
    · contradiction
  refine ⟨h,?_,?_,?_,k,?_⟩
  · exact fun n => Bool.false_ne_true (n.1 skeptic ⟨Or.inr rfl,rfl⟩)
  · refine ⟨?_,fun z => Bool.false_ne_true (z mixed (Or.inl (Or.inr rfl)))⟩
    rintro s ⟨(rfl|rfl)|rfl,e⟩ <;> exact e
  · exact ⟨fun s h₁ => before.2.2.1.1 s ((k s).mp h₁),
      fun z => Bool.false_ne_true (z skeptic ⟨Or.inr rfl,rfl⟩)⟩
  intro s hs b
  unfold recognize
  rw [hs.2]

theorem physical_reminder (f : Bool → Bool) :
    Complete physics actual doubts ∧ ¬Knows (After (fun s => f (physics s)) actual doubts) Y ∧
    ¬(∀ s, doubts s → f (physics s) = align s) := by
  refine ⟨?_,fun h => Bool.false_ne_true (h skeptic ⟨⟨Or.inr rfl,rfl⟩,rfl⟩),?_⟩
  · rintro s ⟨(rfl|rfl)|rfl,_⟩ <;> rfl
  intro h
  have e := (h skeptic ⟨Or.inr rfl,rfl⟩).symm.trans
    (h actual ⟨Or.inl before.2.1,rfl⟩)
  contradiction

theorem chronology (W : Domain) (ha : W actual) :
    (Realizable physics W initial Y ↔ DuplicateAgainst physics W Y actual) ∧
    (Realizable physics W doubts Y ↔ DuplicateAgainst physics W Y actual) ∧
    (independent W → Realizable physics W doubts Y → adverse W Y) := by
  have later := bridge_cost (physical_reminder id).1 ha
    (show doubts actual from ⟨Or.inl before.2.1,rfl⟩) histories.2.2.2.1
  exact ⟨bridge_cost before.1 ha before.2.1 before.2.2.1,later,
    fun h b => lewis W _ h expanded.2.1 (later.mp b)⟩

theorem already :
    (∀ s, doubts s → nameSample s) ∧ (∀ s, After sample actual doubts s ↔ doubts s) ∧
    (∀ q, ¬Learns sample actual doubts q) := by
  refine ⟨histories.2.2.1.1,fun _ => ⟨And.left,fun hs => ⟨hs,hs.2⟩⟩,?_⟩
  exact fun _ h => h.2 (fun s hs => h.1 s ⟨hs,hs.2⟩)

theorem exclusive :
    (∀ s, initial s → ∃ t, initial t ∧ absent t ∧ physics t = physics s) ∧
    ¬independent initial ∧ ¬adverse initial absent ∧
    (∀ s, richer s → After sample actual richer s → Y s) := by
  refine ⟨fun s hs => ⟨actual,before.2.1,rfl,(before.1 s hs).symm⟩,
    ?_,fun ⟨_,h,_,n⟩ => n h.2,?_⟩
  · intro h
    rcases h mixed (Or.inr rfl) with e|e
    · exact Bool.false_ne_true (congrArg sample e)
    · exact Bool.false_ne_true (congrArg World.alien e)
  · rintro s ((rfl|rfl)|rfl) ⟨_,e⟩
    · rfl
    · contradiction
    · contradiction

def enlarged (s : World) := richer s ∨ s = skeptic

theorem reopening :
    independent enlarged ∧ adverse enlarged Y ∧
    Realizable physics enlarged initial Y ∧ Learns sample actual initial Y ∧
    ¬Learns sample actual enlarged Y ∧
    (∀ b : Domain, (∀ s, enlarged s → b s) → ¬Knows (After sample actual b) Y) := by
  refine ⟨?_,⟨bare,⟨Or.inl (Or.inr rfl),rfl⟩,rfl,Bool.false_ne_true⟩,
    fun s h => ⟨s,Or.inl (Or.inl h),rfl,Iff.rfl⟩,before.2.2.1,?_,?_⟩
  · rintro s (h|rfl)
    · exact Or.inl (expanded.1 s h)
    · exact Or.inr rfl
  · exact fun h => Bool.false_ne_true (h.1 skeptic ⟨Or.inr rfl,rfl⟩)
  exact fun _ link h => Bool.false_ne_true (h skeptic ⟨link _ (Or.inr rfl),rfl⟩)

def identityDomain (s : World) := identityView s.c
theorem frege :
    independent identityDomain ∧ identityDomain actual ∧
    ¬Realizable physics identityDomain initial Y ∧
    ¬Realizable physics identityDomain doubts Y ∧
    OldFact identityDomain initial Y ∧ OldFact identityDomain doubts Y := by
  have ha : identityDomain actual := ⟨rfl,rfl⟩
  have n : ¬DuplicateAgainst physics identityDomain Y actual := by
    rintro ⟨s,h,e,no⟩
    exact no (h.2.trans e)
  have a := chronology _ ha
  have old (b : Domain) (h : Complete physics actual b) : OldFact identityDomain b Y := by
    apply (old_fact_iff _ _ _).mpr
    exact fun s hs hp => hp.2.trans (h s hs)
  exact ⟨fun _ => id,ha,fun h => n (a.1.mp h),fun h => n (a.2.1.mp h),
    old _ before.1,old _ (physical_reminder id).1⟩

def different : World := ⟨⟨false,false,false⟩,false⟩
def twoProfiles (s : World) : Prop := initial s ∨ s = different
def noContrast (s : World) : Prop := ¬sample s = false
theorem plural :
    within twoProfiles actual ∧ within twoProfiles different ∧
    physics actual ≠ physics different ∧ ¬Y different ∧
    Realizable physics twoProfiles initial Y ∧
    FixedByPhysics physics (within twoProfiles) Y ∧ ¬adverse twoProfiles Y := by
  have a : within twoProfiles actual := ⟨Or.inl before.2.1,rfl⟩
  have ok : ∀ s, within twoProfiles s → s.c.others = physics s := by
    rintro s ⟨(rfl|rfl)|rfl,h⟩
    · rfl
    · exact (Bool.false_ne_true h.symm).elim
    · rfl
  refine ⟨a,⟨Or.inr rfl,rfl⟩,Ne.symm Bool.false_ne_true,Bool.false_ne_true,
    fun s h => ⟨s,Or.inl h,rfl,Iff.rfl⟩,?_,?_⟩
  · intro s t hs ht e
    change s.c.others = true ↔ t.c.others = true
    rw [ok s hs,ok t ht,e]
  exact fun ⟨s,h,e,n⟩ => n ((ok s h).trans e)

theorem negative_form :
    positive noContrast ∧ Learns sample actual initial noContrast ∧
    adverse richer noContrast ∧ ¬adverse richer absent := by
  have pos : positive noContrast := fun _ => id
  have learn : Learns sample actual initial noContrast :=
    ⟨fun _ hs e => Bool.false_ne_true (e.symm.trans hs.2),
     fun h => h mixed (Or.inr rfl) rfl⟩
  exact ⟨pos,learn,jackson _ _ _ expanded.1 pos before.1
    (fun s h => ⟨s,Or.inl h,rfl,Iff.rfl⟩) learn,absence.2.2.2⟩

end Exchange

end Philosophy.Arguments.Mary
end
