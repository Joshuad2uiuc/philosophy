module

public import Philosophy.Arguments.Death.Readings
public import Philosophy.Arguments.Death.Comparison

/-!
# Epicurus — Why death is nothing to us

A credible painful episode can ground personal concern here if that same prospect preserves the
source of experience up to the episode.
-/

@[expose] public section
namespace Philosophy.Arguments.Death

namespace Revision
open Comparison Comparison.Focus
structure Stage where
  senses : Bool
  sourceRetained : Bool
structure History where
  stages : List Stage
  same : Bool
def vivid (h : History) := h.stages.all (fun s => s.senses)
def chain (h : History) := h.stages.all (fun s => s.sourceRetained)
variable {W : Type}
def restrict (i : Inquiry W) (admit : W → Bool) : Inquiry W :=
  {i with supports := fun w => i.supports w && admit w}

-- Only qualify the target of a dated episode. Death and lost
-- opportunities continue to have their original tests.
-- A complete stage record starts at date zero. Changes beyond the
-- anticipated episode have no bearing on the status of that episode.
def through (h : History) : Focus → History
  | atDate t => {h with stages := h.stages.take (t+1)}
  | _ => h
def forMe (i : Inquiry W) (h : W → History) (rule : History → Bool) :=
  restrict i (fun w => match i.focus w with
    | atDate t => rule (through (h w) (atDate t))
    | _ => true)

def evidence (i : Inquiry W) (w : W) :=
  w ∈ i.conceivable ∧ i.supports w = true ∧
  response .precise (i.forecast w) (i.focus w) = true

theorem at_once (i : Inquiry W) (admit : W → Bool) :
    warranted (restrict i admit) = true ↔ ∃ w, evidence i w ∧ admit w = true := by
  rw [prospect]
  constructor
  · rintro ⟨w,mem,ok,p⟩
    have z := Bool.and_eq_true_iff.mp ok
    exact ⟨w,⟨mem,z.1,p⟩,z.2⟩
  · rintro ⟨w,⟨mem,ok,p⟩,a⟩
    exact ⟨w,mem,Bool.and_eq_true_iff.mpr ⟨ok,a⟩,p⟩

theorem personal (i : Inquiry W) (h : W → History)
    (dated : ∀ w, ∃ t, i.focus w = atDate t) :
    warranted (forMe i h chain) = true ↔ ∃ w, evidence i w ∧ chain (through (h w) (i.focus w)) = true := by
  unfold forMe
  rw [at_once]
  apply exists_congr
  intro w
  obtain ⟨t,e⟩ := dated w
  simp [e]

theorem loss (i : Inquiry W) (h : W → History)
    (dated : ∀ w, ∃ t, i.focus w = atDate t) :
    (warranted i = true ∧ warranted (forMe i h chain) = false) ↔
    (∃ w, evidence i w) ∧ ∀ w, evidence i w → chain (through (h w) (i.focus w)) = false := by
  rw [prospect,← Bool.not_eq_true,personal i h dated]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun w p => (by rw [← Bool.not_eq_true]; exact fun e => b ⟨w,p,e⟩)⟩
  · rintro ⟨a,b⟩
    exact ⟨a,fun ⟨w,c,g⟩ => Bool.noConfusion ((b w c).symm.trans g)⟩

theorem original (i : Inquiry W) (h : W → History)
    (joined : ∀ w, chain (through (h w) (i.focus w)) = true) :
    forMe i h chain = i := by
  have e : (fun w => match i.focus w with
      | atDate t => chain (through (h w) (atDate t))
      | _ => true) = fun _ => true := by
    funext w
    have k := joined w
    cases q : i.focus w <;> simp_all
  exact (congrArg (restrict i) e).trans (by simp [restrict])

theorem no_death (i : Inquiry W) (h : W → History)
    (d : ∀ w, i.focus w = beingDead) :
    warranted (forMe i h chain) = false := none_dead _ d

def limit (lasting same : Bool) : History :=
  ⟨[⟨true,true⟩,⟨false,lasting⟩,⟨true,true⟩],same⟩
def givenReport := faithful (fixed dentist) (atDate 2)

theorem inherited : actualHarm givenReport = true ∧ warranted givenReport = true :=
  ⟨rfl,rfl⟩

theorem contrast (lasting same : Bool) :
    let h := fun _ : Future => limit lasting same
    warranted (forMe givenReport h vivid) = false ∧
    warranted (forMe givenReport h chain) = lasting ∧
    warranted (forMe givenReport h History.same) = same := by
  cases lasting <;> cases same <;> exact ⟨rfl,rfl,rfl⟩

theorem identity_granted :
    let h := fun _ : Future => limit false true
    warranted (forMe givenReport h History.same) = true ∧
    warranted (forMe givenReport h chain) = false :=
  ⟨(contrast false true).2.2,(contrast false true).2.1⟩

def split : Inquiry Bool :=
  ⟨true,[true,false],fun _ => true,
   fun b => if b then {life := ⟨0,[0,0]⟩} else dentist,fun _ => atDate 2⟩
def histories (b : Bool) := limit b true

theorem separate :
    warranted split = true ∧
    (∃ w, w ∈ split.conceivable ∧ split.supports w = true ∧ chain (histories w) = true) ∧
    warranted (forMe split histories chain) = false :=
  ⟨rfl,⟨true,.head _,rfl,rfl⟩,rfl⟩
def laterBreak : History := ⟨[⟨true,true⟩,⟨false,true⟩,⟨true,true⟩,⟨false,false⟩],true⟩
theorem after_episode :
    chain laterBreak = false ∧
    warranted (forMe givenReport (fun _ => laterBreak) chain) = true :=
  ⟨rfl,rfl⟩
end Revision

end Philosophy.Arguments.Death
end
