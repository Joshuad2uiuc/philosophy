module

public import Philosophy.Arguments.TheGiven.Reconstruction

/-!
# Sellars — The Myth of the Given

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.TheGiven

/-!
## Alternative premises

Does an accessible check that sometimes misses green defeat an otherwise reliable report?
-/

namespace Alternatives
open Reconstruction

-- Controlled neutral trials. First bit indicates operating phase.
abbrev Channel := Bool → Bool → Bool
def safe (c : Channel) := ∀ p g, c p g = true → g = true
def responsive (c : Channel) := ∀ p, c p true = true
def credible (c : Channel) := safe c ∧ ∃ p, c p true = true
def off : Channel := fun _ _ => false
def flicker : Channel := fun p g => p && g
def first : Channel := fun _ g => reports actual.fault true g
def indiscriminate : Channel := fun _ _ => true

theorem controls (c : Channel) : safe c ∧ responsive c ↔
    (∀ p, c p false = false) ∧ (∀ p, c p true = true) := by
  constructor
  · rintro ⟨s,r⟩
    refine ⟨fun p => ?_, r⟩
    cases eq : c p false
    · rfl
    · exact (Bool.false_ne_true (s _ _ eq)).elim
  · rintro ⟨w,g⟩
    refine ⟨?_,g⟩
    intro p sample h
    cases sample
    · rw [w] at h
      exact (Bool.false_ne_true h).elim
    · rfl

theorem separation : safe off ∧ ¬ credible off ∧
    credible flicker ∧ ¬ responsive flicker ∧ ¬ credible indiscriminate := by
  refine ⟨fun _ _ h => (Bool.false_ne_true h).elim, ?_, ⟨?_, true, rfl⟩,
    fun h => Bool.false_ne_true (h false), fun h => Bool.false_ne_true (h.1 false false rfl)⟩
  · rintro ⟨_,p,h⟩
    exact Bool.false_ne_true h
  · intro p g
    simp [flicker]

-- A second check with no affirmative output suspends, never negates.
def retained (available : Channel → Prop) :=
  thermometer actual ∧ ∀ c, available c → credible c → c false actual.green = true

def menu (a : Prop) (c : Channel) := c = off ∨ c = first ∨ (a ∧ c = flicker)

theorem access (a : Prop) : retained (menu a) ↔ ¬ a := by
  constructor
  · exact fun h ha => Bool.false_ne_true
      (h.2 flicker (Or.inr (Or.inr ⟨ha,rfl⟩)) separation.2.2.1)
  · intro ha
    refine ⟨identical_reports.1, ?_⟩
    rintro c (rfl|rfl|⟨a',_⟩) hc
    · exact (separation.2.1 hc).elim
    · rfl
    · exact (ha a').elim

theorem contrast : credible first ∧ retained (menu False) ∧ ¬ entitled True instrument ∧
    ¬ retained (menu True) ∧ entitled True trained := by
  refine ⟨⟨?_,false,rfl⟩,(access False).mpr id, identical_reports.2.2.1,
    fun h => (access True).mp h trivial, identical_reports.2.1⟩
  intro p g
  simp [first,reports,actual]

def phaseRetention (available : Channel → Prop) :=
  thermometer actual ∧ ∀ c, available c → credible c → c false true = true →
    c false actual.green = true

theorem phase_control (available : Channel → Prop) : phaseRetention available :=
  ⟨identical_reports.1, fun _ _ _ h => h⟩

end Alternatives

/-!
## Boundary case

When does a calibrated lamp reading apply to this observation?
-/

namespace Boundary
open Reconstruction
open Reconstruction.Test
variable {I : Type}
def checked (route : I → Prop) (meter : I → Bool) (w : Setup) :=
  compatible False (fun k => k = freshWhite) w ∧
  ∃ i, route i ∧ w.neutral = meter i

theorem coverage (route : I → Prop) (meter : I → Bool) :
    (∀ w, checked route meter w → responsible w) ↔ ∀ i, route i → meter i = true := by
  constructor
  · intro h i hi
    have test : checked route meter ⟨false,false,meter i,true⟩ := by
      refine ⟨⟨by simp [token,reports,actual],fun _ => rfl,?_⟩,i,hi,rfl⟩
      rintro _ rfl
      rfl
    exact (h _ test).2
  · rintro h w ⟨⟨_,_,seen⟩,i,hi,g⟩
    exact ⟨(reliable_iff _).mpr (by simpa [reading,reports,actual] using seen freshWhite rfl),g.trans (h i hi)⟩

def either (_ : Bool) := True
def known (i : Bool) := i = true
theorem contrast :
    checked either id actual ∧ checked known id actual ∧
    (∀ w, checked either (fun _ => true) w → responsible w) ∧
    ¬ (∀ w, checked either id w → responsible w) ∧
    (∀ w, checked known id w → responsible w) ∧
    ¬ (∃ i, ∀ j, either j → j = i) := by
  refine ⟨⟨real_case _ _,true,True.intro,rfl⟩,⟨real_case _ _,true,rfl,rfl⟩,
    (coverage _ _).mpr (fun _ _ => rfl),fun h => Bool.false_ne_true ((coverage _ _).mp h false True.intro),
    (coverage _ _).mpr (fun _ e => e),?_⟩
  rintro ⟨i,h⟩
  exact Bool.false_ne_true ((h false True.intro).trans (h true True.intro).symm)

theorem original (route : I → Prop) (meter : I → Bool) :
    (∀ w, checked route meter w → responsible w) ↔
    recognized False (fun k => k = freshWhite ∨ (k = light ∧ ∀ i, route i → meter i = true)) := by
  rw [coverage, condition_test]
  simp
end Boundary

/-!
## Related arguments

Must defending an immediate report presuppose earlier authoritative reports?
-/

namespace Exchange
open Reconstruction
theorem regress (A R : Nat → Prop) (defense : ∀ n, A n → R n)
    (past : ∀ n, R n → ∃ m, m < n ∧ A m) (n : Nat) : ¬ A n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    obtain ⟨m,e,a⟩ := past _ (defense n h)
    exact ih m e a

theorem silence (w : Setup) (s : Bool)
    (h : reports w.earlierFault true s = false) (stable : w.earlierFault = w.fault) :
    law w := by
  rw [reliable_iff,←stable]
  simp [reports] at h
  exact h.2

variable {I T : Type}
def fits (o : I → Bool) (p : I → T) (f : T → Bool) :=
  ∀ i, f (p i) = o i
def good (g : T) (f : T → Bool) := ∀ t, f t = true → t = g
def defends (g : T) (o : I → Bool) (deck : (I → T) → Prop)
    (hit : Prop) (stable : Prop) :=
  ∀ p old now, deck p → fits o p old → (hit → old g = true) →
    (stable → ∀ t, now t = true → old t = true) → good g now
def cover (g : T) (o : I → Bool) (deck : (I → T) → Prop)
    (hit : Prop) :=
  ∀ p old, deck p → fits o p old → (hit → old g = true) →
    ∀ t, t ≠ g → ∃ i, p i = t ∧ o i = false

theorem exact_defense (g : T) (o : I → Bool) (deck : (I → T) → Prop)
    (hit : Prop) : defends g o deck hit True ↔ cover g o deck hit := by
  classical
  constructor
  · intro h p old d f e t ne
    apply Classical.byContradiction
    intro miss
    let altered := fun s => if s = t then true else old s
    have same : fits o p altered := by
      intro i
      unfold altered
      split
      · rename_i eq
        cases oi : o i
        · exact False.elim (miss ⟨i,eq,oi⟩)
        rfl
      exact f i
    have preserve : hit → altered g = true := by intro h'; simp [altered,Ne.symm ne,e h']
    exact ne (h p altered altered d same preserve (fun _ _ => id) t (by simp [altered]))
  · intro c p old now d f e s t y
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,eq,x⟩ := c p old d f e t ne
    have a := f i
    rw [eq,s trivial _ y,x] at a
    contradiction
def full (p : I → T) := ∀ t, ∃ i, p i = t
theorem shuffled (g : T) (o : I → Bool)
    (one : ∀ i k, o i = true → o k = true → i = k) :
    defends g o full True True := by
  intro p old now d f hit stable t y
  obtain ⟨i,hi⟩ := d t
  obtain ⟨k,hk⟩ := d g
  have e := one i k ((f i).symm.trans (hi.symm ▸ stable trivial t y))
    ((f k).symm.trans (hk.symm ▸ hit trivial))
  exact hi.symm.trans ((congrArg p e).trans hk)

def same (p : Bool → Bool) := p = id
theorem swapped : full (id : Bool → Bool) ∧ fits id id (id : Bool → Bool) ∧
    defends true id full True True ∧ ¬defends true id full False True ∧
    ¬defends true id full True False ∧ defends true id same False True := by
  refine ⟨fun t => ⟨t,rfl⟩,fun _ => rfl,
    shuffled _ _ (fun i k hi hk => hi.trans hk.symm),?_,?_,?_⟩
  · intro h
    have impossible := h Bool.not Bool.not Bool.not (fun t => ⟨!t,by simp⟩)
      (fun i => by simp) (fun f => f.elim) (fun _ _ => id) false rfl
    cases impossible
  · intro h
    have impossible := h id id (fun _ => true) (fun t => ⟨t,rfl⟩)
      (fun _ => rfl) (fun _ => rfl) (fun f => f.elim) false rfl
    cases impossible
  · rintro _ old now (rfl : _ = id) f _ st t y
    exact (f t).symm.trans (st trivial t y)

theorem omitted :
    ¬defends true (fun _ : Unit => true) (fun p => p () = true) True True := by
  intro h
  have impossible := h (fun _ => true) (fun _ => true) (fun _ => true)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => id) false rfl
  cases impossible

def allOthers (p : Option Bool → Option Bool) := ∀ t, ∃ i, p i = some t
def deckMinus : Option Bool → Option Bool
  | none => some true
  | some _ => some false
def prone (x : Option Bool) := x != some false
theorem missing_green : full (id : Option Bool → Option Bool) ∧
    fits Option.isNone id Option.isNone (T := Option Bool) ∧
    defends (none : Option Bool) (@Option.isNone Bool) full True True ∧
    ¬defends none Option.isNone allOthers True True := by
  refine ⟨fun t => ⟨t,rfl⟩,fun _ => rfl,shuffled _ _ ?_,?_⟩
  · intro i k
    cases i <;> cases k <;> simp
  · intro h
    have d : allOthers deckMinus := by
      intro t
      cases t
      · exact ⟨some false,rfl⟩
      · exact ⟨none,rfl⟩
    have bad := h deckMinus prone prone d (fun i => by cases i <;> rfl)
      (fun _ => rfl) (fun _ _ => id) (some true) rfl
    cases bad

def history (n : Nat) :=
  if n < 2 then defends true (fun _ : Unit => true) (fun p => p () = true) True True
  else defends true id full True True
theorem first :
    (∀ m, m < 2 → ¬ history m) ∧ history 2 ∧ token actual = true ∧
    (∀ w : Setup, fits id id (reports w.earlierFault true) →
      (∀ t, reports w.fault true t = true → reports w.earlierFault true t = true) →
      w.neutral = true → token w = true → w.green = true) := by
  refine ⟨fun m h => by simpa [history,h] using omitted,
    by simpa [history] using swapped.2.2.1,rfl,?_⟩
  intro w f stable lit yes
  have ok : law w := swapped.2.2.1 id _ _ (fun t => ⟨t,rfl⟩) f
    (fun _ => by simp [reports]) (fun _ => stable)
  exact indicator ⟨ok,lit⟩ yes
def knownNegative (p : Bool → Bool) := p false = false
theorem negative_only :
    defends true id knownNegative False True ∧ knownNegative id ∧
    (∃ p, knownNegative p ∧ ¬full p) ∧
    ∀ p f, knownNegative p → fits id p f → full p := by
  refine ⟨(exact_defense _ _ _ _).mpr ?_,rfl,
    ⟨fun _ => false,rfl,fun all => by obtain ⟨_,bad⟩ := all true; cases bad⟩,?_⟩
  · intro p f d _ _ t ne
    cases t
    · exact ⟨false,d,rfl⟩
    contradiction
  · intro p f d a t
    cases t
    · exact ⟨false,d⟩
    have x := a false
    have y := a true
    unfold knownNegative at d
    rw [d] at x
    cases h : p true
    · rw [h,x] at y
      contradiction
    exact ⟨true,h⟩

open Test
theorem return_to_token (lightSeen : Prop) :
    recognized True (fun t => t = pastWhite ∨ t = light ∧ lightSeen) ↔ lightSeen := by
  simp [condition_test]
end Exchange

end Philosophy.Arguments.TheGiven
end
