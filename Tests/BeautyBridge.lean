module

import Philosophy.Connections.SleepingBeauty

/-! Independent uses of the correspondence at live and null boundaries. -/
namespace Tests.BeautyBridge
open Philosophy.Arguments.SleepingBeauty.Reconstruction
open Philosophy.Epistemology.SleepingBeauty
open Philosophy.Connections.SleepingBeauty

/-- A reader of the three-paper development can recover both older
center profiles even when the announcement uses a different scale. -/
example {w : Table} {later : Odds} (protocol : w.Protocol)
    (sym : w.Symmetry) (u : w.Update later) :
    (later.Has 1 2 → ∃ k, 0 < k ∧ project w = ⟨k,k,k⟩) ∧
    (w.awake.Has 1 2 → ∃ k, 0 < k ∧ project w = ⟨2*k,k,k⟩) := by
  have e := (embed_project_iff (w := w)).mpr protocol.1
  have both := prior_correspondence (c := project w) (after := later) (by rw [e]; exact u)
  rw [e] at both
  exact ⟨fun h => (elga_iff _).mp (both.1.mpr ⟨protocol,sym,h⟩),
    fun h => (lewis_iff _).mp (both.2.mpr ⟨protocol,sym,h⟩)⟩

/-- The old boundary has positive realizations of any scale. The
conditioning event remains live even when Tuesday disappears. -/
example (k : Nat) (live : 0 < k) :
    let c := Centers.mk k k 0
    (embed c).Update ⟨1,1⟩ ∧ (embed c).awake.Has 1 2 ∧
      ¬(embed c).Protocol ∧ ¬TailsIndifference c := by
  intro c
  have u : (embed c).Update ⟨1,1⟩ := by
    simp [c,embed,Table.Update,Table.onMonday,Odds.Same,Odds.Has,Odds.total]
    omega
  have both := (Philosophy.Connections.SleepingBeauty.two_halves_iff u).mpr ⟨k,live,rfl⟩
  refine ⟨u,both.1,?_,?_⟩
  · simp [protocol_iff,c]
  intro h
  have e := (symmetry_iff.mp h).1
  exact Nat.ne_of_gt live e

/-- The same update cannot preserve both halves in any live instance.
A rejection of the update does not by itself force either answer. -/
example :
    (∃ (v : Centers) (later : Odds), (embed v).Protocol ∧
      Awake v 1 1 ∧ Monday v 2 1 ∧ later.Has 1 2 ∧ ¬(embed v).Update later) ∧
    (∃ (v : Centers) (later : Odds), (embed v).Protocol ∧
      ¬Awake v 1 1 ∧ ¬later.Has 1 2 ∧ ¬(embed v).Update later) := by
  obtain ⟨v,later,sym,a,cond,tuesday,second,_⟩ := live_divergence
  have p := (lewis_transfer sym a (Odds.same_refl (a := (embed v).onMonday) cond.1)).1
  refine ⟨⟨v,later,p,a,cond,second,(revision_iff_tuesday a second).mpr tuesday⟩,
    ⟨1,1,1⟩,⟨2,1⟩,?_⟩
  rw [protocol_iff]
  simp [Awake, SameShare, Table.Update, embed, Table.onMonday,
    Odds.Same, Odds.Has, Odds.total]

/-- Bare equality of zero tails masses permits no conditional. -/
example :
    let c := Centers.mk 3 0 0
    (embed c).Symmetry ∧ ¬TailsIndifference c := by
  intro c
  exact ⟨rfl,fun h => empty_conditional 1 1 h⟩

end Tests.BeautyBridge
