module

public import Philosophy.Arguments.RingOfGyges.Readings
public import Philosophy.Arguments.RingOfGyges.Comparison

/-!
# Plato — The Ring of Gyges

Use a consistent record of what the agent reflectively endorses under the relevant description.
Distinguish title as understood from title as determined.
-/

@[expose] public section
namespace Philosophy.Arguments.RingOfGyges

namespace Revision

open Comparison Rule Reason

structure Case where
  ownedByOther : Bool
  understoodOther : Bool
  correctedApproval : Option Bool

def informed : Case := ⟨true,true,none⟩
def mistaken : Case := ⟨true,false,none⟩

def publicRecord (e : Case) : Comparison.Record :=
  if e.ownedByOther then approves throne else noneKnown

theorem actual :
    ¬excludes price (publicRecord informed) ∧ ¬excludes price (publicRecord mistaken) ∧
    excludes central (publicRecord informed) ∧ excludes central (publicRecord mistaken) :=
  ⟨Comparison.single.1,Comparison.single.1,Comparison.single.2.2,Comparison.single.2.2⟩

abbrev Policy := Bool → Prop

def fits (p : Policy) (e : Case) :=
  p e.understoodOther ∧ match e.correctedApproval with
  | none => True
  | some b => (p e.ownedByOther ↔ b = true)

/-- Project only approval of taking what belongs to another onto the
    inherited domain of violations. -/
def policyRecord (e : Case) : Comparison.Record :=
  fun a => ∃ p, fits p e ∧ (a throne ↔ p true)

theorem split :
    fits (fun k => k = false) mistaken ∧ fits (fun _ => True) mistaken ∧
    ¬fits (fun k => k = false) informed ∧ fits (fun _ => True) informed := by
  simp [fits,informed,mistaken]

theorem test (e : Case) :
    excludes central (policyRecord e) ↔ ∀ p, fits p e → p true := by
  constructor
  · intro h p f
    apply Classical.byContradiction
    intro n
    exact h ⟨fun _ => False,⟨p,f,iff_of_false id n⟩,1,by decide,fun _ a => False.elim a⟩
  · rintro h ⟨a,⟨p,f,t⟩,v,_,k⟩
    exact k throne (t.mpr (h p f)) ⟨rfl,rfl⟩

theorem revision :
    excludes central (policyRecord informed) ∧
    ¬excludes central (policyRecord mistaken) := by
  rw [test,test]
  exact ⟨fun _ h => h.1,fun h => Bool.noConfusion (h _ split.1)⟩

def correction (b : Bool) := {mistaken with correctedApproval := some b}

theorem corrected (b : Bool) :
    (∃ p, fits p (correction b)) ∧
    (excludes central (policyRecord (correction b)) ↔ b = true) := by
  let p : Policy := fun k => k = false ∨ b = true
  have a : fits p (correction b) := by simp [fits,correction,mistaken,p]
  rw [test]
  refine ⟨⟨p,a⟩,fun h => ?_,fun v q u => ?_⟩
  · exact (h p a).resolve_left (by decide)
  · exact (show q true ↔ b = true from u.2).mpr v

theorem policy_cost (e : Case) (possible : ∃ p, fits p e) :
    ¬excludes price (policyRecord e) := by
  obtain ⟨p,h⟩ := possible
  intro n
  refine n ⟨fun c => c = throne ∧ p true,⟨p,h,by simp⟩,1,by decide,?_⟩
  rintro _ ⟨rfl,_⟩ a
  exact (by decide +kernel : ¬(100:Rat) < 1) a.2

theorem recover (e : Case) (h : e.understoodOther = true)
    (u : e.correctedApproval = none) : policyRecord e = approves throne := by
  funext a
  apply propext
  constructor
  · rintro ⟨p,f,k⟩
    exact k.mpr (h ▸ f.1)
  · intro v
    exact ⟨fun _ => True,by simp [fits,u],iff_of_true v trivial⟩

theorem pair :
    ¬paired central (policyRecord informed) (policyRecord mistaken) ∧
    paired central (policyRecord informed) (policyRecord (correction true)) ∧
    ¬paired central (policyRecord informed) (policyRecord (correction false)) :=
  ⟨fun h => revision.2 h.2,⟨revision.1,(corrected true).2.mpr rfl⟩,
   fun h => Bool.noConfusion ((corrected false).2.mp h.2)⟩

def reverseMistake : Case := ⟨false,true,none⟩

theorem apparent :
    ¬excludes central (publicRecord reverseMistake) ∧
    excludes central (policyRecord reverseMistake) ∧
    fits (fun _ => True) reverseMistake := by
  rw [recover _ (by rfl) (by rfl)]
  exact ⟨(Comparison.weaker central).1, Comparison.single.2.2,by simp [fits,reverseMistake]⟩

def privateRecord (e : Comparison.Record) : Comparison.Record :=
  fun a => e a ∧ ∃ p : Policy, a throne ↔ p true

theorem restore (r : Rule) (e : Comparison.Record) :
    excludes r (privateRecord e) ↔ excludes r e := by
  have eq : privateRecord e = e := by
    funext a
    exact propext ⟨And.left,fun h => ⟨h,fun _ => a throne,Iff.rfl⟩⟩
  rw [eq]

theorem two_known :
    (∀ r, ¬paired r (policyRecord informed) noneKnown) ∧
    paired central (policyRecord informed) (policyRecord informed) ∧
    ¬paired price (policyRecord informed) (policyRecord informed) ∧
    ¬paired central scoffs scoffs := by
  rw [recover informed rfl rfl]
  exact ⟨Comparison.judgments.1,Comparison.judgments.2.2.2.1,
    Comparison.judgments.2.1,Comparison.judgments.2.2.2.2.2.2⟩

def live (e : Case) := ∃ p, fits p e

theorem feasibility (e : Case) :
    live e ↔ e.correctedApproval = some false → e.understoodOther ≠ e.ownedByOther := by
  constructor
  · rintro ⟨p,h,k⟩ b m
    rw [b] at k
    rw [m] at h
    exact Bool.noConfusion (k.mp h)
  · intro a
    refine ⟨fun i => i = e.understoodOther ∨ e.correctedApproval = some true, Or.inl rfl,?_⟩
    cases b : e.correctedApproval with
    | none => trivial
    | some v =>
      cases v
      · simp [Ne.symm (a b)]
      · simp

def justified (r : Rule) (e : Case) := live e ∧ excludes r (policyRecord e)

theorem usable :
    justified central informed ∧ ¬justified central mistaken ∧
    live mistaken ∧ ¬justified price informed ∧ ¬justified price mistaken := by
  exact ⟨⟨⟨_,split.2.2.2⟩,revision.1⟩,fun h => revision.2 h.2,⟨_,split.1⟩,
    fun h => policy_cost _ h.1 h.2,fun h => policy_cost _ h.1 h.2⟩

def changed : Case := {informed with correctedApproval := some false}

theorem incompatible (r : Rule) :
    ¬live changed ∧ excludes r (policyRecord changed) ∧ ¬justified r changed ∧
    (∃ earlier later : Policy, earlier changed.understoodOther ∧
       ¬later changed.ownedByOther ∧ earlier ≠ later) := by
  have f : ¬live changed := by simp [feasibility,changed,informed]
  refine ⟨f,?_,fun h => f h.1,fun _ => True,fun _ => False,trivial,id,?_⟩
  · rintro ⟨_,⟨p,u,_⟩,_⟩
    exact f ⟨p,u⟩
  · intro h
    have a : True = False := congrFun h true
    exact Eq.mp a trivial

theorem positive (e : Case) :
    justified central e ↔ live e ∧
      (e.understoodOther = true ∨
        (e.ownedByOther = true ∧ e.correctedApproval = some true)) := by
  unfold justified
  rw [test]
  constructor
  · rintro ⟨⟨p,a⟩,h⟩
    refine ⟨⟨p,a⟩,?_⟩
    let q : Policy := fun k => k = e.understoodOther ∨
      (k = e.ownedByOther ∧ e.correctedApproval = some true)
    have z : fits q e := by
      refine ⟨Or.inl rfl,?_⟩
      cases b : e.correctedApproval with
      | none => trivial
      | some v =>
        cases v
        · have m := (feasibility e).mp ⟨p,a⟩ b
          simp [q,b,Ne.symm m]
        · simp [q,b]
    have s := h q z
    unfold q at s
    grind
  · rintro ⟨l,r⟩
    refine ⟨l,?_⟩
    rintro p ⟨a,b⟩
    rcases r with t | ⟨w,t⟩
    · exact t ▸ a
    · rw [t,w] at b
      exact b.mpr rfl

end Revision

end Philosophy.Arguments.RingOfGyges
end
