module

public import Philosophy.Arguments.SleepingBeauty.Reconstruction
public import Philosophy.Epistemology.SleepingBeauty.Pust

/-!
# From three centers to two stages of credence

The reconstruction records odds p to q. Its `Monday` concerns a conditional
in the waking distribution. The three-paper development records probabilities
as fractions and gives the later judgment its own weights. The probability
corresponding to p to q is p/(p+q). Moving from the conditional to that later
judgment takes the extra `Table.Update` equation of Elga and Lewis.

The embedding fills the excluded heads-Tuesday cell with zero. The inverse
works on precisely that part of the four-cell space. Positive Monday and
Tuesday weights are additional requirements of the new protocol. The old
two-halves witness survives the embedding but lies on its null-Tuesday
boundary. Pust's double-halfer can keep Tuesday live by giving up the update.

These translations concern the credences in the reconstruction. They make
no identification of an awakening with a betting settlement and provide
no new justification for conditionalizing on temporal information.
-/

@[expose] public section
namespace Philosophy.Connections.SleepingBeauty
open Philosophy.Arguments.SleepingBeauty
open Philosophy.Arguments.SleepingBeauty.Reconstruction
open Philosophy.Epistemology.SleepingBeauty

def embed (c : Centers) : Table := ⟨c.hm,c.tm,0,c.tt⟩
def project (w : Table) : Centers := ⟨w.hm,w.tm,w.tt⟩

variable {c : Centers} {w : Table} {after : Odds}

theorem project_embed (v : Centers) : project (embed v) = v := rfl

theorem embed_project_iff : embed (project w) = w ↔ w.ht = 0 := by
  cases w
  simp [embed,project,eq_comm]

theorem protocol_iff : (embed c).Protocol ↔ 0 < c.hm + c.tm ∧ 0 < c.tt := by
  simp [embed,Table.Protocol,Table.OpenDays,Table.onMonday,Table.onTuesday,Odds.total]

/-- Empty denominators stay excluded on both sides. -/
theorem share_iff (x y p q : Nat) :
    SameShare x y p q ↔ (Odds.mk x y).Has p (p+q) := Iff.rfl

theorem awake_iff (p q : Nat) :
    Awake c p q ↔ (embed c).awake.Has p (p+q) := Iff.rfl

theorem conditional_iff (p q : Nat) :
    Monday c p q ↔ (embed c).onMonday.Has p (p+q) := Iff.rfl

/-- The prior conditional can be read as a verdict after learning the day
exactly to the extent that the update identifies these two probabilities. -/
theorem monday_iff (u : (embed c).Update after) (p q : Nat) :
    Monday c p q ↔ after.Has p (p+q) :=
  (conditional_iff p q).trans (Odds.same_iff u _ _).symm

/-- Agreement on all such verdicts also recovers the update, provided
the old conditioning event is live. Otherwise both sides could be empty. -/
theorem update_iff (live : 0 < c.hm + c.tm) :
    (embed c).Update after ↔ ∀ p q, Monday c p q ↔ after.Has p (p+q) := by
  refine ⟨fun u => monday_iff u,fun k => ?_⟩
  exact (k c.hm c.tm).mp ⟨live,live,rfl⟩

/-- A conditional indifference assertion requires tails to be possible.
Equality of the two raw masses alone allows both to vanish. -/
theorem symmetry_iff :
    TailsIndifference c ↔ (embed c).Symmetry ∧ 0 < c.tm + c.tt := by
  rw [TailsIndifference,ratio_iff]
  simp [Table.Symmetry,embed,and_comm]

/-- Recover the new domain and all exact center ratios from the older
Elga premises. The posterior need not use the units of the prior. -/
theorem elga_transfer (sym : TailsIndifference c) (fair : Monday c 1 1)
    (u : (embed c).Update after) :
    (embed c).Protocol ∧ (embed c).awake.Has 1 3 ∧ after.Has 1 2 := by
  obtain ⟨k,hk,eq⟩ := (elga_iff c).mp ⟨sym,fair⟩
  have protocol : (embed c).Protocol := protocol_iff.mpr (by rw [eq]; simp; omega)
  have later := (monday_iff u 1 1).mp fair
  exact ⟨protocol,Elga.one_third protocol (symmetry_iff.mp sym).1 u later,later⟩

/-- The old Lewis premise already grants the retained waking probability.
It does not establish Lewis's argument from the absence of relevant news. -/
theorem lewis_transfer (sym : TailsIndifference c) (keep : Awake c 1 1)
    (u : (embed c).Update after) :
    (embed c).Protocol ∧ (embed c).awake.Has 1 2 ∧ after.Has 2 3 := by
  obtain ⟨k,hk,eq⟩ := (lewis_iff c).mp ⟨sym,keep⟩
  have protocol : (embed c).Protocol := protocol_iff.mpr (by rw [eq]; simp; omega)
  have first := (awake_iff 1 1).mp keep
  exact ⟨protocol,first,Lewis.two_thirds protocol (symmetry_iff.mp sym).1 u first⟩

/-- The exact numerical boundary includes degenerate days and requires
no assumption about the division of weight within tails. -/
theorem two_halves_iff (u : (embed c).Update after) :
    (embed c).awake.Has 1 2 ∧ after.Has 1 2 ↔
      ∃ k, 0 < k ∧ c = ⟨k,k,0⟩ :=
  (and_congr (awake_iff 1 1).symm (monday_iff u 1 1).symm).trans
    (Reconstruction.two_halves_iff c)

/-- Both pairs of starting points transfer in both directions.
The older context supplies all day-positivity assumptions in the forward
direction. The reverse direction needs a live tails conditional. -/
theorem prior_correspondence (u : (embed c).Update after) :
    ((TailsIndifference c ∧ Monday c 1 1) ↔
      (embed c).Protocol ∧ (embed c).Symmetry ∧ after.Has 1 2) ∧
    ((TailsIndifference c ∧ Awake c 1 1) ↔
      (embed c).Protocol ∧ (embed c).Symmetry ∧ (embed c).awake.Has 1 2) := by
  have back (p : (embed c).Protocol) (s : (embed c).Symmetry) : TailsIndifference c := by
    have live := (protocol_iff.mp p).2
    exact symmetry_iff.mpr ⟨s,by omega⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨s,m⟩
    exact ⟨(elga_transfer s m u).1,(symmetry_iff.mp s).1,(monday_iff u 1 1).mp m⟩
  · rintro ⟨p,s,f⟩
    exact ⟨back p s,(monday_iff u 1 1).mpr f⟩
  · rintro ⟨s,k⟩
    exact ⟨(lewis_transfer s k u).1,(symmetry_iff.mp s).1,(awake_iff _ _).mp k⟩
  rintro ⟨p,s,f⟩
  exact ⟨back p s,(awake_iff _ _).mpr f⟩

/-- For a fixed pair of half judgments, a positive Tuesday mass is
necessary and sufficient for failure of the numerical update.
The forward direction restores the update at zero Tuesday mass.
Pust's argument supplies the converse without tails symmetry. -/
theorem revision_iff_tuesday (first : Awake c 1 1) (later : after.Has 1 2) :
    ¬(embed c).Update after ↔ 0 < c.tt := by
  have original := first
  rw [Awake,ratio_iff] at original
  have hm : c.hm = c.tm + c.tt := by omega
  have live : 0 < c.hm := by omega
  constructor
  · intro revised
    by_cases h : 0 < c.tt
    · exact h
    have eq : c = ⟨c.hm,c.hm,0⟩ := by
      cases c
      simp at *
      omega
    have mon := ((Reconstruction.two_halves_iff c).mpr ⟨c.hm,live,eq⟩).2
    have half : (embed c).onMonday.Same ⟨1,1⟩ := (conditional_iff 1 1).mp mon
    exact (revised (Odds.transport (b := ⟨1,1⟩) later (Odds.same_symm half))).elim
  intro tuesday
  have p : (embed c).Protocol := protocol_iff.mpr ⟨by omega,tuesday⟩
  exact Pust.two_halves_require_revision p ((awake_iff _ _).mp first) later

/-- The old Monday conditional and the new Monday judgment diverge in
a live double-halfer model. The example uses the actual Lewis prior. -/
theorem live_divergence :
    ∃ (v : Centers) (later : Odds), TailsIndifference v ∧ Awake v 1 1 ∧
      Monday v 2 1 ∧ 0 < v.tt ∧ later.Has 1 2 ∧ ¬(embed v).Update later := by
  obtain ⟨_,b,_,_,z,_,p,_,sym,_,⟨_,f,_⟩,_,second,_⟩ := Pust.three_policies
  have e := (embed_project_iff (w := b)).mpr p.1
  have live := (protocol_iff (c := project b)).mp (e.symm ▸ p)
  have oldSym : TailsIndifference (project b) :=
    symmetry_iff.mpr ⟨sym,by have := live.2; omega⟩
  have a : Awake (project b) 1 1 := (awake_iff 1 1).mpr (by rw [e]; exact f)
  exact ⟨project b,z,oldSym,a,Reconstruction.lewis _ oldSym a,live.2,second,
    (revision_iff_tuesday a second).mpr live.2⟩

/-- Projecting an experiment with a heads-Tuesday cell can change the
waking answer even when both days are live and the update holds. -/
theorem projection_loss :
    ∃ (v : Table) (later : Odds), v.OpenDays ∧ v.Update later ∧
      v.awake.Has 1 2 ∧ later.Has 1 2 ∧ ¬Awake (project v) 1 1 := by
  obtain ⟨v,later,days,h,_,first,second,u⟩ := Pust.heads_on_tuesday
  refine ⟨v,later,days,u,first,second,?_⟩
  simp only [Table.awake,Odds.Has,Odds.total] at first
  rw [Awake,ratio_iff]
  unfold project
  simp only
  omega

end Philosophy.Connections.SleepingBeauty
end
