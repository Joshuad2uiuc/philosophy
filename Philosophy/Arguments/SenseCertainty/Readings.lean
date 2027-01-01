module

public import Philosophy.Arguments.SenseCertainty.Reconstruction

/-!
# Hegel — Sense-certainty

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SenseCertainty

/-!
## Alternative premises

Can repeated readings distinguish playback from a stored reference without identifying the
writing time?
-/

namespace Alternatives
open Reconstruction Reconstruction.Moment
variable {T K : Type}
def Matches (P : K → T → Prop) (C : T → Prop) (o : T) (u v : Reading T) :=
  ∀ r, C r → ∀ k, P k (u.atTime o r) ↔ P k (v.atTime o r)

theorem same_phase :
    Matches phase night firstNight stored fresh ∧
      night earlierNight ∧ stored.atTime firstNight earlierNight ≠ fresh.atTime firstNight earlierNight :=
  ⟨fun _ h _ => iff_of_true (by simp [phase, night, stored]) h, by simp [night], by simp [stored, fresh]⟩

theorem crossing :
    ¬ Matches phase (fun t => night t ∨ t = noon) firstNight stored fresh :=
  fun h => ((h noon (Or.inr rfl) ()).mp (by simp [phase, night, stored])) rfl

theorem unknown_origin (P : K → T → Prop) (C : T → Prop) (seen : ∃ t, C t) :
    (∃ o, Matches P C o stored fresh) ↔
      ∀ r, C r → ∀ s, C s → ∀ k, P k r ↔ P k s := by
  constructor
  · rintro ⟨o,h⟩ r cr s cs k
    exact (h r cr k).symm.trans (h s cs k)
  obtain ⟨r,h⟩ := seen
  exact fun agree => ⟨r, agree r h⟩

theorem no_common_record :
    (¬ ∃ o, Matches phase (fun _ => True) o stored fresh) ∧
    (∀ r k, phase k (stored.atTime firstNight r) ↔ phase k (stored.atTime earlierNight r)) := by
  refine ⟨fun h => ?_, fun _ _ => iff_of_true (by simp [phase, night, stored]) (by simp [phase, night, stored])⟩
  have p := (unknown_origin phase (fun _ => True) ⟨noon,trivial⟩).mp h
  exact (p firstNight trivial noon trivial ()).mp (by simp [phase, night]) rfl
end Alternatives

/-!
## Boundary case

Can one writing interval explain opposite answers about night?
-/

namespace Boundary
open Reconstruction
variable {T I : Type}
def fixed (a : T → Prop) (p : T → Bool) (v : I → Bool) :=
  ∃ t, a t ∧ ∀ i, p t = v i
def flexible (a : T → Prop) (p : T → Bool) (v : I → Bool) :=
  ∀ i, ∃ t, a t ∧ p t = v i
def throughout (a : T → Prop) (p : T → Bool) (v : I → Bool) :=
  (∃ t, a t) ∧ ∀ t, a t → ∀ i, p t = v i

theorem shared (a : T → Prop) (p : T → Bool) (v : I → Bool) (i : I) :
    fixed a p v ↔ flexible a p v ∧ ∀ j, v j = v i := by
  constructor
  · rintro ⟨t,h,e⟩
    exact ⟨fun j => ⟨t,h,e j⟩,fun j => (e j).symm.trans (e i)⟩
  · rintro ⟨f,c⟩
    obtain ⟨t,h,e⟩ := f i
    exact ⟨t,h,fun j => e.trans (c j).symm⟩

def dawn (t : Nat) := t = 4 ∨ t = 5
def night (t : Nat) := decide (t < 5)
theorem contrasts :
    (∀ t, dawn t → t < 12) ∧ flexible dawn night id ∧ ¬fixed dawn night id ∧
    fixed dawn night (fun _ : Bool => true) ∧
    ¬throughout dawn night (fun _ : Bool => true) ∧
    throughout (fun t => t = 4) night (fun _ : Bool => true) := by
  refine ⟨by unfold dawn; omega,?_,?_,⟨4,.inl rfl,fun _ => rfl⟩,?_,
    ⟨⟨4,rfl⟩,by rintro _ rfl _; rfl⟩⟩
  · intro i
    cases i
    · exact ⟨5,.inr rfl,rfl⟩
    · exact ⟨4,.inl rfl,rfl⟩
  · intro h
    cases ((shared _ _ _ false).mp h).2 true
  · intro h
    cases h.2 5 (.inr rfl) true

theorem anchor_still_fails :
    anchored (stored : Reading Nat) ∧
    ¬singlesOut (fun (_ : Unit) t => night t = true) 4 := by
  exact ⟨fun _ _ => rfl,fun s => (by decide : (3:Nat) ≠ 4) (s 3 (fun _ _ => rfl))⟩
theorem denial :
    ¬throughout dawn night (fun _ : Bool => false) ∧
    ¬(∃ t, dawn t ∧ night t = true ∧ night t = false) ∧
    throughout (fun t => t = 3 ∨ t = 4) night (fun _ : Bool => true) := by
  refine ⟨fun h => ?_,?_,⟨⟨3,.inl rfl⟩,?_⟩⟩
  · cases h.2 4 (.inl rfl) false
  · rintro ⟨_,_,h,g⟩
    cases h.symm.trans g
  · rintro _ (rfl|rfl) _ <;> rfl
end Boundary

/-!
## Related arguments

Does the generality of “now” force a night inscription to refer to noon when reread?
-/

namespace Exchange
open Reconstruction
def night (n : Int) : Bool := n % 2 == 0
def profile (b : Bool) (n : Int) : Prop := night n = b
def respects (u : Reading Int) (f : Int → Int) : Prop :=
  ∀ a r, u.atTime (f a) (f r) = f (u.atTime a r)
def generalRule (u : Reading Int) : Prop :=
  ∀ f, (∀ i, night (f i) = night i) → (∀ i, f (f i) = i) → respects u f

theorem playback :
    generalRule fresh ∧ onlyCurrent (fresh : Reading Int) ∧
    ¬ ∃ u, onlyCurrent u ∧ keeps profile u := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro h
  exact (by unfold profile night; decide : ¬ profile true 1) (((fresh_criterion _).mp h true 0 1).mp rfl)

theorem record :
    generalRule stored ∧ anchored (stored : Reading Int) ∧ keeps profile stored ∧
    ¬ recoverable profile := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => id, ?_⟩
  intro h
  exact (by decide : (2:Int) ≠ 0) ((denials profile 0).mp ((record_test _).mp h 0)
    2 (fun _ => Iff.rfl))

def swap (x y t : Int) := if t = x then y else if t = y then x else t
theorem contrast (u : Reading Int) (h : keeps profile u) (g : generalRule u)
    (o r : Int) (diff : night o ≠ night r) : u.atTime o r = o := by
  let x := u.atTime o r
  have nx : night x = night o := h o r _ rfl
  have xr : x ≠ r := fun e => diff (nx.symm.trans (congrArg night e))
  by_cases xo : x = o
  · exact xo
  obtain ⟨y,yx,yo,yr,ny⟩ : ∃ y, y ≠ x ∧ y ≠ o ∧ y ≠ r ∧ night y = night x := by
    by_cases hh : x+2 ≠ o ∧ x+2 ≠ r
    · exact ⟨x+2,by omega,hh.1,hh.2,by simp [night]⟩
    by_cases jj : x+4 ≠ o ∧ x+4 ≠ r
    · exact ⟨x+4,by omega,jj.1,jj.2,by unfold night; congr 1; omega⟩
    exact ⟨x+6,by omega,by omega,by omega,by unfold night; congr 1; omega⟩
  have stable : ∀ i, night (swap x y i) = night i := by
    intro i
    unfold swap
    split <;> grind
  have rev : ∀ i, swap x y (swap x y i) = i := by
    intro i
    unfold swap
    grind
  have e := g _ stable rev o r
  have so : swap x y o = o := by simp [swap,Ne.symm xo,Ne.symm yo]
  have sr : swap x y r = r := by simp [swap,Ne.symm xr,Ne.symm yr]
  rw [so,sr] at e
  change x = swap x y x at e
  simp [swap,Ne.symm yx] at e

def matching : Reading Int :=
  ⟨fun o r => if night o = night r then r else o, fun t => by simp⟩
theorem matching_works : generalRule matching ∧ keeps profile matching ∧
    matching.atTime 0 2 ≠ 0 := by
  refine ⟨?_,?_,by decide⟩
  · intro f h _ a r
    simp [matching,h,apply_ite f]
  · intro o r b h
    unfold profile at *
    simp only [matching]
    split <;> grind
theorem forced_iff (o r : Int) :
    (∀ u, generalRule u → keeps profile u → u.atTime o r = o) ↔
    o = r ∨ night o ≠ night r := by
  constructor
  · intro h
    by_cases hr : night o = night r
    · exact .inl (by simpa [matching,hr] using
        (h _ matching_works.1 matching_works.2.1).symm)
    exact .inr hr
  · rintro (rfl|d) u g h
    · exact u.original _
    exact contrast u h g o r d

def two : Reading (Option Bool) :=
  ⟨fun a r => match r with
    | none => a.map (fun b => !b)
    | some _ => a, fun t => by cases t <;> rfl⟩
theorem small :
    keeps (fun b t => t.isSome = b) two ∧ two.atTime (some false) none ≠ some false ∧
    ∀ f : Bool → Bool, (∀ i, f (f i) = i) → ∀ a r,
      two.atTime (a.map f) (r.map f) = (two.atTime a r).map f := by
  refine ⟨?_,by decide,?_⟩
  · intro a r b h
    cases a <;> cases r <;> exact h
  · intro f rev a r
    have inj : f false ≠ f true := fun e => by
      have bad := congrArg f e
      rw [rev, rev] at bad
      contradiction
    cases r
    · cases a with
      | none => rfl
      | some i =>
        cases i <;> cases h : f true <;> cases g : f false <;> simp_all [two]
    · rfl

def ordered (u : Reading Int) : Prop :=
  ∀ f, (∀ i, night (f i) = night i) → (∀ i, f (i+1) = f i+1) → respects u f
def latest : Reading Int :=
  ⟨fun o r => if night o = night r then r else r-1, fun t => by simp⟩
theorem schedule : ordered latest ∧ keeps profile latest ∧
    (∀ o r, o ≤ r → o ≤ latest.atTime o r ∧ latest.atTime o r ≤ r ∧
      ∀ i, i ≤ r → night i = night o → i ≤ latest.atTime o r) := by
  refine ⟨?_,?_,?_⟩
  · intro f h g a r
    have hh := g (r-1)
    rw [Int.sub_add_cancel] at hh
    simp only [latest,h]
    split <;> omega
  · intro o r b h
    unfold profile at *
    rw [← h]
    simp only [latest]
    split
    · exact Eq.symm (by assumption)
    · rename_i d
      apply Bool.eq_iff_iff.mpr
      simp [night] at *
      have neq : o % 2 ≠ r % 2 := fun e => d (by rw [e])
      omega
  · intro o r le
    simp only [latest]
    split
    · exact ⟨le,Int.le_refl _,fun _ hi _ => hi⟩
    · rename_i d
      have ne : o ≠ r := fun e => d (congrArg night e)
      refine ⟨by omega,by omega,?_⟩
      intro i hi he
      have ne' : i ≠ r := fun e => d (he.symm.trans (congrArg night e))
      omega

theorem moving :
    (∃ f : Int → Int, (∀ i, night (f i) = night i) ∧
     (∀ i, f (i+1) = f i+1) ∧ f 0 ≠ 0) ∧
    ordered stored ∧ latest.atTime 0 3 = 2 ∧ stored.atTime (0:Int) 3 = 0 ∧
    ¬ generalRule latest := by
  refine ⟨⟨fun i => i+2,fun i => by simp [night],fun i => by change i+1+2=i+2+1; omega,by decide⟩,
    fun _ _ _ _ _ => rfl,rfl,rfl,?_⟩
  intro g
  exact (by decide : latest.atTime 0 3 ≠ 0) (contrast latest schedule.2.1 g 0 3 (by decide))
end Exchange

end Philosophy.Arguments.SenseCertainty
end
