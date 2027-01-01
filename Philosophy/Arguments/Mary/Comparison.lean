module

public import Philosophy.Arguments.Mary.Reconstruction

/-!
# Jackson — Mary’s room

Does the release case refute the specified theory’s claim to cover every fact about others’
prior experience?
-/

@[expose] public section
namespace Philosophy.Arguments.Mary

namespace Comparison

open Reconstruction
abbrev Claim := Case → Prop
abbrev Inventory := Claim → Prop
structure Course where
  previous : Claim
  possible : Claim
  processes : Inventory
  theory : Inventory
  teachable : Inventory
  incl : ∀ q, processes q → theory q

def studied (c : Course) (list : Inventory) := ∀ q, list q → Knows c.previous q
def allKnown (c : Course) := studied c c.theory
def processKnown (c : Course) := studied c c.processes
def could (c : Course) := ∀ q, c.theory q → c.teachable q
def learned (c : Course) := Learns Case.own tomato c.previous targetRed
def newFact (c : Course) := learned c ∧ ¬ OldFact c.possible c.previous targetRed

def inventory (short : Bool) (c : Course) :=
  if short then c.processes else c.theory

-- Coarse identity on genuine possibilities vs the particular judgment.
def same (facts : Bool) (c : Course) (q : Claim) :=
  if facts then SameFact c.possible q targetRed else q = targetRed
def includes (short facts : Bool) (c : Course) :=
  ∃ q, inventory short c q ∧ same facts c q

def reject (short facts : Bool) (c : Course) :=
  learned c ∧ ¬ includes short facts c

theorem rule (s f : Bool) (c : Course) (done : studied c (inventory s c)) :
    learned c ∧ (f = true → ¬ OldFact c.possible c.previous targetRed) → reject s f c := by
  · rintro ⟨new,novel⟩
    refine ⟨new,?_⟩
    rintro ⟨q,hq,eq⟩
    have old := done q hq
    cases f
    · have e : q = targetRed := eq
      exact new.2 (e ▸ old)
    · exact novel rfl ⟨q,old,eq⟩

theorem full (s f : Bool) (c : Course) (done : allKnown c) (gain : newFact c) :
    reject s f c := by
  apply (rule s f c _)
  · exact ⟨gain.1,fun _ => gain.2⟩
  · cases s
    · exact done
    · exact fun q h => done q (c.incl q h)

theorem closure (f : Bool) (c : Course) (done : processKnown c) (gain : newFact c) :
    reject true f c ∧ (reject false f c ↔ ¬ includes false f c) := by
  exact ⟨(rule true f c done) ⟨gain.1,fun _ => gain.2⟩,
    ⟨fun h => h.2,fun h => ⟨gain.1,h⟩⟩⟩

def syllabus (q : Claim) := q = dossier
def expanded (q : Claim) := syllabus q ∨ q = targetRed
def classOnly (p : Claim) : Course :=
  ⟨room,p,syllabus,syllabus,syllabus,fun _ => id⟩
def extra : Course := ⟨room,matched,syllabus,expanded,expanded,fun _ => Or.inl⟩
def incomplete : Course := ⟨room,matched,expanded,expanded,expanded,fun _ => id⟩

theorem witness (p : Claim) : allKnown (classOnly p) := by
  rintro q eq
  change q = dossier at eq
  rw [eq]
  exact old_fact_new_way.2.1

theorem complete_history : allKnown (classOnly matched) ∧ newFact (classOnly matched) :=
  ⟨witness _,new_fact_reading.1,new_fact_reading.2.1⟩

theorem self_rep (f : Bool) (c : Course) : same f c targetRed := by
  cases f
  · exact rfl
  · exact fun _ _ => Iff.rfl

theorem process_case (f : Bool) :
    (∀ c, processKnown c → newFact c → reject true f c) ∧
    (processKnown extra ∧ newFact extra ∧ ¬ reject false f extra ∧ ¬ allKnown extra) := by
  refine ⟨fun c h g => (closure f c h g).1,witness matched,complete_history.2,?_,?_⟩
  · exact fun h => h.2 ⟨targetRed,Or.inr rfl,self_rep _ _⟩
  · exact fun h => new_fact_reading.1.2 (h targetRed (Or.inr rfl))

theorem teachability (s f : Bool) :
    could incomplete ∧ newFact incomplete ∧ ¬ processKnown incomplete ∧
    ¬ reject s f incomplete := by
  refine ⟨fun _ => id,complete_history.2,?_,?_⟩
  · exact fun h => new_fact_reading.1.2 (h targetRed (Or.inr rfl))
  · intro h
    apply h.2
    exact ⟨targetRed,by cases s <;> exact Or.inr rfl,self_rep _ _⟩

theorem alias (s : Bool) :
    ∀ c, allKnown c → learned c → reject s false c := by
  intro c known gain
  apply rule s false c _ ⟨gain,by simp⟩
  cases s
  · exact known
  · exact fun q h => known q (c.incl q h)

theorem same_underlying (s : Bool) :
    let c := classOnly identityView
    allKnown c ∧ learned c ∧ OldFact c.possible c.previous targetRed ∧
    reject s false c ∧ ¬ reject s true c := by
  intro c
  refine ⟨witness _,old_fact_new_way.1,old_fact_new_way.2.2.2.1,alias s c (witness _) old_fact_new_way.1,?_⟩
  exact fun h => h.2 ⟨dossier,by cases s <;> rfl,old_fact_new_way.2.2.1⟩

-- First access to a sample and the ability to match it are separate
-- from the prior state of the judgment about other subjects.
def exposure (t : Bool) := if t then some tomato.own else none
def recognizes (t b : Bool) := exposure t = some b
def imagine (t : Bool) : Option (Unit → Bool) := exposure t |>.map (fun q _ => q)

def familiar : Course :=
  {classOnly matched with previous := fun k => dossier k ∧ targetRed k}

theorem skill (s f : Bool) :
    allKnown familiar ∧ processKnown familiar ∧
    exposure false = none ∧ exposure true = some tomato.own ∧
    ¬ recognizes false true ∧ recognizes true true ∧
    imagine false = none ∧ imagine true = some (fun _ => tomato.own) ∧
    ¬ reject s f familiar := by
  have mastered : allKnown familiar := by
    intro q eq k h
    change q = dossier at eq
    rw [eq]
    exact h.1
  refine ⟨mastered,mastered,rfl,rfl,by intro h; contradiction,rfl,rfl,rfl,?_⟩
  intro h
  apply h.1.2
  rintro k eq
  exact eq.2

def reduction (c : Course) :=
  ∀ q, c.theory q → ∃ p, c.processes p ∧ SameFact c.possible p q

theorem representatives (c : Course) (bridge : reduction c) :
    includes false true c ↔ includes true true c := by
  constructor
  · rintro ⟨q,h,matchQ⟩
    obtain ⟨p,proc,samePQ⟩ := bridge q h
    exact ⟨p,proc,fun i hi => (samePQ i hi).trans (matchQ i hi)⟩
  · rintro ⟨p,h,matchP⟩
    exact ⟨p,c.incl p h,matchP⟩

theorem repair (c : Course) (done : processKnown c) (gain : newFact c)
    (bridge : reduction c) : reject false true c :=
  ⟨gain.1,fun inc => (process_case true).1 c done gain |>.2 ((representatives c bridge).mp inc)⟩

theorem distinction :
    let c := {extra with possible := identityView}
    processKnown c ∧ reduction c ∧ ¬ allKnown c ∧ learned c ∧
    ¬ reject false true c := by
  intro c
  refine ⟨witness identityView,?_,?_,old_fact_new_way.1,?_⟩
  · intro q h
    refine ⟨dossier,rfl,?_⟩
    change q = dossier ∨ q = targetRed at h
    rcases h with rfl | rfl
    · exact fun _ _ => Iff.rfl
    · exact old_fact_new_way.2.2.1
  · exact fun done => old_fact_new_way.1.2 (done targetRed (Or.inr rfl))
  · exact fun h => h.2 ⟨targetRed, Or.inr rfl,self_rep _ _⟩

def prepared : Course :=
  {incomplete with previous := familiar.previous}

theorem prior (s f : Bool) :
    allKnown prepared ∧ processKnown prepared ∧ includes s f prepared ∧
    ¬ recognizes false true ∧ recognizes true true ∧
    imagine false = none ∧ imagine true = some (fun _ => tomato.own) ∧
    ¬ reject s f prepared := by
  have done : allKnown prepared := by
    intro q h k prev
    change q = dossier ∨ q = targetRed at h
    rcases h with rfl | rfl
    · exact prev.1
    · exact prev.2
  have inc : includes s f prepared :=
    ⟨targetRed,by cases s <;> exact Or.inr rfl,self_rep _ _⟩
  exact ⟨done,done,inc,by intro h; contradiction,rfl,rfl,rfl,fun h => h.2 inc⟩

end Comparison

end Philosophy.Arguments.Mary
end
