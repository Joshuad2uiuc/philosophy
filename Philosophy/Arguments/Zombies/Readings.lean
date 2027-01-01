module

public import Philosophy.Arguments.Zombies.Reconstruction

/-!
# Chalmers — Philosophical zombies

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Zombies

/-!
## Alternative premises

Can agreement with actual physical duplicates establish determination across all matching
worlds?
-/

namespace Alternatives
open Reconstruction
variable {C W S F L : Type}
def agrees (m : Space C W S F L) (q : W → Prop) :=
  ∀ u v, m.Structural u → m.Structural v → m.filler u = m.filler v → (q u ↔ q v)

def screen (m : Space C W S F L) (q : W → Prop) :=
  ∃ test : F → Prop, ∀ w, m.Structural w → (test (m.filler w) ↔ q w)

theorem local_agreement (m : Space C W S F L) (q : W → Prop) (h : agrees m q) :
    m.Fixed q := fun w hw => h w m.here hw.1 m.actual_full.1 hw.2

theorem factor (m : Space C W S F L) (q : W → Prop) :
    agrees m q ↔ screen m q := by
  constructor
  · intro h
    refine ⟨fun x => ∃ w, m.Structural w ∧ m.filler w = x ∧ q w, ?_⟩
    intro w hw
    exact ⟨fun ⟨v,hv,e,g⟩ => (h v w hv hw e).mp g, fun g => ⟨w, hw, rfl, g⟩⟩
  · rintro ⟨test,H⟩ u v hu hv e
    rw [←H u hu, ←H v hv, e]

def sample (q : Fin 3 → Prop) : Space (Fin 3) (Fin 3) Unit Bool Unit where
  actual := 0
  base := id
  mark := fun _ => ()
  shape := fun _ => ()
  filler := fun w => decide (w = 0)
  minimal := fun _ => True
  minimalHere := True.intro
  experience := fun _ => q

def gap := sample (fun w => w ≠ 1)
def uniform := sample (fun w => w = 0)

theorem counter :
    gap.q2 gap.here ∧ gap.Alignment ∧ gap.One demand ∧
    gap.RussellianPattern gap.q2 ∧ ¬screen gap gap.q2 := by
  refine ⟨by change (0 : Fin 3) ≠ 1; decide, fun _ _ _ h => h, ⟨1,(gap.primary_test 1).mpr
    ⟨⟨rfl,True.intro⟩,rfl,fun h => h rfl⟩⟩, ?_, ?_⟩
  · refine ⟨?_, 1, ⟨rfl,True.intro⟩, by decide, fun h => h rfl⟩
    intro w hw
    have eq : decide (w = 0) = true := hw.2
    rw [of_decide_eq_true eq]
    exact Iff.rfl
  · intro h
    have e := (factor gap gap.q2).mpr h 2 1 ⟨rfl,True.intro⟩ ⟨rfl,True.intro⟩ rfl
    exact e.mp (by change (2 : Fin 3) ≠ 1; decide) rfl
theorem positive_only (m : Space C W S F L) (q : W → Prop) :
    screen m q ↔
    ∀ u, m.Structural u → q u → ∀ v, m.Structural v → m.filler u = m.filler v → q v := by
  rw [←factor]
  exact ⟨fun h u hu yes v hv e => (h u v hu hv e).mp yes,
    fun h u v hu hv e => ⟨fun x => h u hu x v hv e, fun y => h v hv y u hu e.symm⟩⟩

theorem control :
    uniform.filler = gap.filler ∧ uniform.RussellianPattern uniform.q2 ∧
    screen uniform uniform.q2 := by
  have h : screen uniform uniform.q2 := by
    refine ⟨fun b => b = true, fun w _ => ?_⟩
    change decide (w = 0) = true ↔ w = 0
    simp
  exact ⟨rfl, ⟨local_agreement _ _ ((factor _ _).mpr h), 1, ⟨rfl, True.intro⟩,
    by decide, by change (1 : Fin 3) ≠ 0; decide⟩, h⟩
end Alternatives

/-!
## Boundary case

Does a pictured zombie with different fillers settle the Russellian alternative?
-/

namespace Boundary
open Reconstruction
inductive W where | here | shown | other
open W

noncomputable def space (x : Prop) : Space W W Unit Bool Unit where
  actual := here
  base := id
  mark _ := ()
  shape _ := ()
  filler w := W.rec (motive := fun _ => Bool) true false true w
  minimal _ := True
  minimalHere := True.intro
  experience _ w := W.rec (motive := fun _ => Prop) True False x w

def Fork {C W S F L : Type} (m : Space C W S F L) :=
  (m.Two duplicate ∧ ¬ m.Fixed m.q2) ∨ m.RussellianPattern m.q2

theorem premises (x : Prop) :
    let m := space x
    m.q2 m.here ∧ openInquiry.Positive demand ∧ openInquiry.Realized m ∧
    m.Alignment ∧ holds (m.diagonal shown) demand ∧
    m.filler shown ≠ m.filler m.here := by
  refine ⟨True.intro,⟨false,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,fun e => Bool.noConfusion e⟩,True.intro,fun _ => True.intro⟩,?_,fun _ _ _ h => h,?_,fun h => Bool.noConfusion h⟩
  · intro c _ _
    refine ⟨if c then here else shown,?_⟩
    intro a
    cases a
    · exact ⟨fun _ => True.intro,fun _ => ⟨rfl,rfl⟩⟩
    · exact Iff.rfl
    · exact ⟨fun _ => True.intro,fun _ => rfl⟩
    · cases c
      · exact ⟨False.elim,fun e => Bool.noConfusion e⟩
      · exact ⟨fun _ => rfl,fun _ => True.intro⟩
  · exact ((space x).primary_test _).mpr ⟨⟨rfl,True.intro⟩,rfl,id⟩

theorem outcomes (x : Prop) :
    let m := space x
    (m.Two duplicate ↔ ¬ x) ∧ (m.Fixed m.q2 ↔ x) ∧
    (m.RussellianPattern m.q2 ↔ x) := by
  let m := space x
  have fixed : m.Fixed m.q2 ↔ x := by
    constructor
    · exact fun h => (h other ⟨⟨rfl,True.intro⟩,rfl⟩).mpr True.intro
    · rintro hx (_|_|_) hf
      · exact Iff.rfl
      · exact False.elim (Bool.noConfusion hf.2)
      · exact ⟨fun _ => True.intro,fun _ => hx⟩
  refine ⟨?_,fixed,fun h => fixed.mp h.1,
    fun h => ⟨fixed.mpr h,shown,⟨rfl,True.intro⟩,(premises x).2.2.2.2.2,id⟩⟩
  constructor
  · rintro ⟨w,hw⟩ hx
    obtain ⟨full,bad⟩ := (m.secondary_test w).mp hw
    exact bad ((fixed.mpr hx w full).mpr True.intro)
  · exact fun h => ⟨other,(m.secondary_test _).mpr ⟨⟨⟨rfl,True.intro⟩,rfl⟩,h⟩⟩

theorem decision (x : Prop) : Fork (space x) ↔ (x ∨ ¬ x) := by
  obtain ⟨z,f,r⟩ := outcomes x
  constructor
  · exact fun h => h.elim (fun a => Or.inr (z.mp a.1)) (fun b => Or.inl (r.mp b))
  · exact fun h => h.elim (fun p => Or.inr (r.mpr p))
      (fun n => Or.inl ⟨z.mpr n,fun h => n (f.mp h)⟩)

theorem covered :
    let m := space False
    m.Coverage ∧ (∀ a, m.diagonal shown a ↔ m.diagonal other a) ∧
    ¬ m.Full shown ∧ m.Full other ∧ m.Two duplicate ∧
    (space True).RussellianPattern (space True).q2 := by
  refine ⟨fun w _ => ⟨w,rfl,rfl⟩,?_,fun h => Bool.noConfusion h.2,
    ⟨⟨rfl,True.intro⟩,rfl⟩,(outcomes False).1.mpr id,
    (outcomes True).2.2.mpr True.intro⟩
  intro a
  cases a
  · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

theorem repair {C V S F L : Type} (m : Space C V S F L) (kept : V → Prop)
    (covers : ∀ w, m.Full w → ∃ v, kept v ∧ m.Full v ∧ (m.q2 v ↔ m.q2 w)) :
    m.Two duplicate ↔ ∃ v, kept v ∧ m.Full v ∧ ¬ m.q2 v := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨full,absent⟩ := (m.secondary_test w).mp h
    obtain ⟨v,k,f,q⟩ := covers w full
    exact ⟨v,k,f,fun yes => absent (q.mp yes)⟩
  · rintro ⟨v,_,f,n⟩
    exact ⟨v,(m.secondary_test _).mpr ⟨f,n⟩⟩

theorem finite_check (x : Prop) [Decidable x] : Fork (space x) :=
  (decision x).mpr (Decidable.em x)

end Boundary

/-!
## Related arguments

Which premise in the two-dimensional argument can Mary’s ignorance of other people’s
experiences support?
-/

namespace Exchange
open Reconstruction

open Letter
-- Hypotheses about the two samples and the observer's time. All share PT.
structure H where
  own : Bool
  other : Bool
  now : Bool
abbrev Question := H → Prop
def red (h : H) := h.other = true
def clock (h : H) := h.now = true
def shared (h : H) := h.own = h.other
def judged (b q : Question) := ∀ h, b h → clock h → q h
def learned (b q : Question) :=
  judged (fun h => b h ∧ h.own = true) q ∧ ¬judged b q

theorem mary :
    learned shared red ∧ ¬learned (fun _ => True) red ∧
    (∀ b, judged b clock) ∧ (∃ h, shared h ∧ ¬clock h) := by
  refine ⟨⟨?_,?_⟩,?_,fun _ _ _ e => e,⟨⟨true,true,false⟩,rfl,Bool.false_ne_true⟩⟩
  · exact fun h hs _ => hs.1.symm.trans hs.2
  · exact fun k => Bool.false_ne_true (k ⟨false,false,true⟩ rfl rfl)
  exact fun k => Bool.false_ne_true (k.1 ⟨true,false,true⟩ ⟨trivial,rfl⟩ rfl)

def indexed (q : Question) := ∀ h k, h.now = k.now → (q h ↔ q k)
theorem observer (b q : Question) (known : q ⟨true,true,true⟩)
    (gap : ¬judged b q) : ¬indexed q := by
  intro all
  exact gap (fun h _ hc => (all h ⟨true,true,true⟩ hc).mpr known)

def profile (q : Question) (h : H) : Assignment
  | P | T => True
  | I => clock h
  | Q => q h
def inquiry (b q keep : Question) : Inquiry H where
  profile := profile q
  pictured := b
  live n h := n = 0 ∨ keep h
  refines := by
    rintro n k le h (e|p)
    · exact Or.inl (by omega)
    · exact Or.inr p

theorem ideal (b q keep : Question) :
    (inquiry b q keep).Positive demand ↔ ∃ h, b h ∧ clock h ∧ ¬q h ∧ keep h := by
  constructor
  · rintro ⟨h,yes,hb,live⟩
    exact ⟨h,hb,yes.1.2,yes.2,(live 1).resolve_left (by decide)⟩
  rintro ⟨h,hb,hc,n,hk⟩
  exact ⟨h,⟨⟨⟨trivial,trivial⟩,hc⟩,n⟩,hb,fun _ => Or.inr hk⟩

def allH : Question := fun _ => True
theorem pressure :
    ¬indexed red ∧ (inquiry shared red allH).Positive demand ∧
    (inquiry shared red red).Initial demand ∧ ¬(inquiry shared red red).Positive demand ∧
    ¬(inquiry shared clock allH).Positive demand := by
  refine ⟨observer shared red rfl mary.1.2,(ideal _ _ _).mpr
    ⟨⟨false,false,true⟩,rfl,rfl,Bool.false_ne_true,trivial⟩,?_,?_,?_⟩
  · exact ⟨⟨false,false,true⟩,⟨⟨⟨trivial,trivial⟩,rfl⟩,Bool.false_ne_true⟩,rfl,Or.inl rfl⟩
  · intro h; obtain ⟨_,_,_,n,k⟩ := (ideal _ _ _).mp h; exact n k
  intro h; obtain ⟨_,_,t,n,_⟩ := (ideal _ _ _).mp h; exact n t

-- Same concepts, different access to them. Every live option satisfies PTI.
def canJudge (access : Prop) (b q : Question) := access ∧ judged b q
def search (b q picture : Question) : Inquiry H where
  profile := profile q
  live _ h := b h ∧ clock h
  pictured := picture
  refines := fun _ _ _ _ p => p

theorem missing_concept :
    let b : Question := fun h => shared h ∧ h.own = true
    ¬canJudge False b red ∧ canJudge True b red ∧
    ¬(search b red allH).Negative demand := by
  refine ⟨fun h => h.1,⟨trivial,mary.1.1⟩,?_⟩
  intro n
  obtain ⟨h,v,bh,t⟩ := n 0
  exact v.2 (mary.1.1 h bh t)

theorem contribution (b q picture : Question) (access : Prop)
    (concept : access) (fails : ¬canJudge access b q) :
    (search b q picture).Negative demand := by
  intro n
  apply Classical.byContradiction
  intro no
  apply fails
  refine ⟨concept,?_⟩
  intro h hb t
  apply Classical.byContradiction
  intro e
  exact no ⟨h,⟨⟨⟨trivial,trivial⟩,t⟩,e⟩,hb,t⟩

def hidden := search shared red red
def plain := search shared red allH
theorem unseen :
    hidden.Negative demand ∧ ¬hidden.Positive demand ∧
    hidden.CPplus closedWorld ∧ ¬hidden.CPminus closedWorld ∧
    ¬closedWorld.One demand ∧ closedWorld.Fixed closedWorld.q2 := by
  have n : hidden.Negative demand :=
    contribution _ _ _ True trivial (fun h => mary.1.2 h.2)
  have none := ideal_without_bridge.2.2.2.2.1
  refine ⟨n,?_,(hidden.cp_exact _).mpr ?_,fun cp => none (cp _ n),
    none,ideal_without_bridge.2.2.2.2.2⟩
  · rintro ⟨h,v,p,_⟩
    exact v.2 p
  intro h p live
  refine ⟨true,?_⟩
  intro a
  have t := (live 0).2
  cases a
  · exact ⟨fun _ => trivial,fun _ => ⟨rfl,rfl⟩⟩
  · exact Iff.rfl
  · exact ⟨fun _ => t,fun _ => rfl⟩
  exact ⟨fun _ => p,fun _ => trivial⟩

theorem seen :
    plain.Positive demand ∧ ¬plain.CPplus closedWorld := by
  have p : plain.Positive demand :=
    ⟨⟨false,false,true⟩,⟨⟨⟨trivial,trivial⟩,rfl⟩,Bool.false_ne_true⟩,
      trivial,fun _ => ⟨rfl,rfl⟩⟩
  exact ⟨p,fun cp => unseen.2.2.2.2.1 (cp _ p)⟩

def experienced (h : H) := h.own = true
def maryStar (pic : Question) := search experienced red pic
def anyFeel (h : H) := red h ∨ h.other = false
theorem familiar :
    ¬learned experienced red ∧ ¬canJudge True experienced red ∧
    (∀ pic, (maryStar pic).Negative demand) ∧ ¬(maryStar red).Positive demand ∧
    (maryStar allH).Positive demand ∧
    ¬(search experienced anyFeel allH).Negative demand := by
  have gap : ¬canJudge True experienced red :=
    fun k => Bool.false_ne_true (k.2 ⟨true,false,true⟩ rfl rfl)
  refine ⟨fun h => gap ⟨trivial,fun s hs t => h.1 s ⟨hs,hs⟩ t⟩,gap,
    fun pic => contribution _ _ pic True trivial gap,?_,?_,?_⟩
  · rintro ⟨_,v,p,_⟩; exact v.2 p
  · exact ⟨⟨true,false,true⟩,⟨⟨⟨trivial,trivial⟩,rfl⟩,Bool.false_ne_true⟩,
      trivial,fun _ => ⟨rfl,rfl⟩⟩
  intro n
  obtain ⟨h,v,_⟩ := n 0
  apply v.2
  change anyFeel h
  unfold anyFeel red
  cases h.other <;> simp

theorem unpictured :
    (maryStar red).CPplus closedWorld ∧ ¬(maryStar red).CPminus closedWorld ∧
    ¬(maryStar allH).CPplus closedWorld := by
  have no := unseen.2.2.2.2.1
  refine ⟨((maryStar red).cp_exact _).mpr ?_,
    fun cp => no (cp _ (familiar.2.2.1 red)),fun cp => no (cp _ familiar.2.2.2.2.1)⟩
  intro h p live
  refine ⟨true,?_⟩
  intro a
  have t := (live 0).2
  cases a
  · exact ⟨fun _ => trivial,fun _ => ⟨rfl,rfl⟩⟩
  · exact Iff.rfl
  · exact ⟨fun _ => t,fun _ => rfl⟩
  exact ⟨fun _ => p,fun _ => trivial⟩

theorem centers (picture : Question) (f : Bool → Bool) (exp : Bool → Bool → Prop)
    (link : ∀ w, exp w w ↔ w = true) :
    (maryStar picture).CPminus (trial f exp) := by
  intro sentence alive
  obtain ⟨h,v,_,t⟩ := alive 0
  have eq : (trial f exp).diagonal h.other = profile red h := by
    funext a
    apply propext
    cases a
    · exact ⟨fun _ => trivial,fun _ => ⟨rfl,rfl⟩⟩
    · exact Iff.rfl
    · exact ⟨fun _ => t,fun _ => rfl⟩
    exact link _
  exact ⟨h.other,eq.symm ▸ v⟩

abbrev Model := Space Bool Bool Unit Bool Unit
def fork (m : Model) :=
  (m.Two duplicate ∧ ¬m.Fixed m.q2) ∨ m.RussellianPattern m.q2

theorem rival_bridges (m : Model) (a : m.q2 m.here) (align : m.Alignment) :
    ((maryStar red).CPminus m → fork m) ∧
    ((maryStar allH).CPplus m → fork m) :=
  ⟨fun cp => m.split a align (cp _ (familiar.2.2.1 red)),
    fun cp => (maryStar allH).two_dimensional m a familiar.2.2.2.2.1
      (((maryStar allH).cp_exact m).mp cp) align⟩

theorem replay :
    fork ordinary ∧ fork intrinsic ∧
    (maryStar red).CPminus shiftedQ ∧ shiftedQ.LocatesQ ∧
    ¬shiftedQ.Alignment ∧ ¬fork shiftedQ := by
  refine ⟨(rival_bridges ordinary rfl direct_result.2.2.1).1
      (centers _ _ _ (fun _ => Iff.rfl)),
    (rival_bridges intrinsic rfl russellian_reply.2.2.1).2
      ((maryStar allH).stronger _ (centers _ _ _ (fun _ => Iff.rfl))),
    centers _ _ _ (fun _ => Iff.rfl),?_,?_,?_⟩
  · intro c d _ _ e
    change c = d at e
    rw [e]
  · intro p
    exact Bool.false_ne_true (p false ⟨rfl,trivial⟩ rfl rfl)
  rintro (⟨_,n⟩|⟨_,_,_,_,n⟩)
  · exact n (fun _ _ => Iff.rfl)
  exact n rfl

-- Enlarge the same comparison by allowing the other person to feel nothing.
def expanded (allowNothing total : Bool) : Inquiry (Option Bool) where
  profile other := testProfile (if total then other.isSome else other.getD false)
  pictured _ := True
  live _ other := allowNothing ∨ other.isSome
  refines := fun _ _ _ _ p => p

theorem strength (allow total : Bool) :
    (expanded allow total).Positive demand ↔ allow ∨ ¬total := by
  constructor
  · rintro ⟨o,v,_,alive⟩
    have e := (profile_zombie _).mp v
    have k := alive 0
    change allow ∨ o.isSome at k
    change (if total then o.isSome else o.getD false) = false at e
    cases total <;> cases o <;> simp_all
  rintro (p|p)
  · refine ⟨none,(profile_zombie _).mpr ?_,trivial,fun _ => Or.inl p⟩
    cases total <;> rfl
  refine ⟨some false,(profile_zombie _).mpr ?_,trivial,fun _ => Or.inr rfl⟩
  simp [p]

theorem alternative :
    ∃ fact, shiftedQ.Represents fact ∧ fact shiftedQ.here ∧
      (¬shiftedQ.Fixed fact ∨ shiftedQ.RussellianPattern fact) ∧
      ¬(∀ w, fact w ↔ shiftedQ.q2 w) := by
  have one := replay.2.2.1 _ (familiar.2.2.1 red)
  obtain ⟨f,r,h,c⟩ := shiftedQ.presentation_route rfl replay.2.2.2.1 one
  refine ⟨f,r,h,c,?_⟩
  intro e
  exact Bool.false_ne_true ((r false rfl).mpr ((e false).mpr rfl))

end Exchange

end Philosophy.Arguments.Zombies
end
