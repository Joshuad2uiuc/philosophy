module

public import Philosophy.Arguments.SenseCertainty.Readings
public import Philosophy.Arguments.SenseCertainty.Comparison

/-!
# Hegel — Sense-certainty

Carrying both reports into a present inference requires agreement on all jointly possible
triples.
-/

@[expose] public section
namespace Philosophy.Arguments.SenseCertainty

namespace Revision
open Comparison

open Reconstruction Reconstruction.Moment
structure Use where
  record : Scene
  live : Scene
  joins : record.right = live.left

def warranted (u : Use) := transfer (compose u.record.openPair u.live.openPair)
def checksNow (u : Use) := linked u.record ∧ warranted u
theorem application (u : Use) (r : linked u.record) (l : linked u.live) :
    checksNow u := ⟨r,stitch r l⟩
theorem exact (u : Use) (r : linked u.record) :
    checksNow u ↔ ∀ b c, u.live.openPair b c → (∃ a, u.record.openPair a b) → b = c := by
  constructor
  · rintro ⟨_,x⟩ b c e ⟨a,h⟩
    have m := (joint _).mp r a b h
    exact m.symm.trans ((joint _).mp x a c ⟨b,h,e⟩)
  intro h
  refine ⟨r,(joint _).mpr ?_⟩
  rintro a c ⟨b,u,v⟩
  exact ((joint _).mp r a b u).trans (h b c v ⟨a,u⟩)
def clock (chime : Bool) : Scene :=
  ⟨fun a b => a = noon ∧ (b = noon ∨ chime = false ∧ b = earlierNight),
    noon,noon,rfl,.inl rfl⟩
def meeting (chime : Bool) : Use := ⟨dated noon,clock chime,rfl⟩
theorem inherited (c : Bool) :
    linked (meeting c).record ∧ actual (meeting c).record ∧
    actual (meeting c).live ∧ (meeting c).live.right = noon :=
  ⟨(joint _).mpr (fun _ _ h => h.1.trans h.2.symm),fun _ => id,fun _ => id,rfl⟩
theorem start (c : Bool) : checksNow (meeting c) ↔ c = true := by
  rw [exact _ (inherited _).1]
  cases c
  · simp only [Bool.false_eq_true,iff_false]
    intro h
    have e : noon = earlierNight :=
      h _ _ ⟨rfl,.inr ⟨rfl,rfl⟩⟩ ⟨noon,rfl,rfl⟩
    cases e
  simp only [iff_true]
  rintro b d ⟨rfl,h|(⟨h,_⟩)⟩ _
  · exact h.symm
  cases h
def sameUse (s : Scene) : Use := ⟨s,dated s.right,rfl⟩
theorem prior (s : Scene) : checksNow (sameUse s) ↔ linked s :=
  ⟨fun h => h.1,fun h => application _ h ((joint _).mpr fun _ _ v => v.1.trans v.2.symm)⟩

def coincident (s : Scene) : Use :=
  ⟨s,⟨Eq,s.right,s.right,rfl⟩,rfl⟩
theorem undated (s : Scene) :
    compose s.openPair (coincident s).live.openPair = s.openPair ∧
    (checksNow (coincident s) ↔ linked s) := by
  have h : compose s.openPair (coincident s).live.openPair = s.openPair := by
    funext a c
    simp [compose,coincident]
  exact ⟨h,fun t => t.1,fun k => ⟨k,application _ k ((joint _).mpr fun _ _ v => v) |>.2⟩⟩
theorem not_from_date :
    ¬ ∃ rule : Scene → Prop, ∀ c, rule (meeting c).record ↔ checksNow (meeting c) := by
  rintro ⟨rule,h⟩
  have f := (h true).mpr ((start true).mpr rfl)
  have e := (start false).mp ((h false).mp f)
  cases e

def after (u : Use) :=
  ∀ a b c, u.record.openPair a b → u.live.openPair b c → a = b ∧ b = c
theorem updated (u : Use) :
    after u ↔ warranted u ∧ transfer (fun a b =>
      u.record.openPair a b ∧ ∃ c, u.live.openPair b c) := by
  unfold warranted
  rw [joint,joint]
  unfold compose after
  constructor
  · intro h
    exact ⟨fun a c ⟨b,g,k⟩ => (h a b c g k).1.trans (h a b c g k).2,
      fun a b ⟨g,c,k⟩ => (h a b c g k).1⟩
  rintro ⟨e,d⟩ a b c g k
  have b1 := d a b ⟨g,c,k⟩
  exact ⟨b1,b1.symm.trans (e a c ⟨b,g,k⟩)⟩
def signal (verify : Bool) : Use :=
  ⟨clock false,⟨fun b c => (verify = true → b = noon) ∧ c = noon,
    noon,noon,fun _ => rfl,rfl⟩,rfl⟩
theorem correction (v : Bool) :
    ¬checksNow (signal v) ∧ warranted (signal v) ∧
    (after (signal v) ↔ v = true) := by
  refine ⟨fun h => ?_,(joint _).mpr ?_,?_⟩
  · have e := (joint _).mp h.1 noon earlierNight ⟨rfl,.inr ⟨rfl,rfl⟩⟩
    cases e
  · exact fun _ _ ⟨_,g,k⟩ => g.1.trans k.2.symm
  constructor
  · intro h
    cases v
    · have e := h noon earlierNight noon ⟨rfl,.inr ⟨rfl,rfl⟩⟩ ⟨by simp,rfl⟩
      cases e.1
    rfl
  exact fun h _ _ _ g k => ⟨g.1.trans (k.1 h).symm,(k.1 h).trans k.2.symm⟩
theorem held (u : Use) (s : linked u.record) : after u ↔ checksNow u := by
  rw [updated]
  exact ⟨fun h => ⟨s,h.1⟩,fun h => ⟨h.2,fun a b t => s a b t.1⟩⟩
theorem final_tests (b : Bool) : after (meeting b) ↔ b = true :=
  (held _ (inherited b).1).trans (start b)
theorem final_return (s : Scene) : after (coincident s) ↔ linked s :=
  ⟨fun h => (joint _).mpr fun a b p => (h a b b p rfl).1,
    fun h => (held _ h).mpr ((undated s).2.mpr h)⟩

end Revision

end Philosophy.Arguments.SenseCertainty
end
