module

public import Philosophy.Arguments.Achilles.Reconstruction

/-!
# Zeno — Achilles and the tortoise

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Achilles

/-!
## Alternative premises

Does a speed limit force Achilles to meet and pass the tortoise?
-/

namespace Alternatives
open Reconstruction

def cap (f : Rat → Rat) (domain : Rat → Prop) : Prop :=
  ∀ s t, s < t → domain t → -(t - s) ≤ f t - f s ∧ f t - f s ≤ t - s

theorem ordinary (r : Race) : cap r.slow (fun _ => True) := by
  intro s t h _
  have p := Rat.mul_lt_mul_of_pos_left h r.moves
  have a := Rat.mul_lt_mul_of_pos_right r.slower (show 0 < t - s by grind)
  unfold Race.slow
  grind

theorem prior_only (r : Race) :
    cap r.jump (fun t => t < r.finish) ∧ Catchups id r.jump r.stage ∧
    r.finish < r.jump r.finish := by
  obtain ⟨_,hits,eq,ahead,_⟩ := r.jumping_race
  refine ⟨?_,hits,ahead _⟩
  intro s t h ht
  rw [←eq t ht, ←eq s (by grind)]
  exact ordinary r s t h trivial

theorem through (r : Race) (A B : Rat → Rat) (hits : Catchups A B r.stage)
    (a : cap A (fun t => t ≤ r.finish)) (b : cap B (fun t => t ≤ r.finish)) :
    A r.finish = B r.finish := by
  have cont (f : Rat → Rat) (c : cap f (fun t => t ≤ r.finish)) :
      LeftContinuous f r.finish := by
    intro ε he
    refine ⟨ε,he,?_⟩
    intro t ht h
    have h' := c t r.finish h (by grind)
    grind
  exact meeting_at_limit r.converges r.stage_before_finish hits (cont A a) (cont B b)

def tie (r : Race) (t : Rat) : Rat := if t < r.finish then r.slow t else t

theorem later (r : Race) :
    cap (tie r) (fun _ => True) ∧
    (∀ t, t ≤ r.finish → tie r t = r.slow t) ∧
    (∀ t, r.finish < t → r.slow t < t ∧ tie r t = t) := by
  have meet := r.arrives
  refine ⟨?_,?_,?_⟩
  · intro s t h _
    have u := ordinary r s t h trivial
    have v := r.before_after s
    have w := r.before_after t
    unfold tie
    split <;> split <;> grind
  · intro t ht
    unfold tie
    split <;> grind
  · intro t ht
    exact ⟨(r.before_after t).2.mpr ht, ite_eq_right (by grind)⟩
end Alternatives

/-!
## Boundary case

Does covering more distance over every equal interval force a finite catch-up?
-/

namespace Boundary
open Reconstruction

def gains (B : Rat → Rat) := ∀ s t : Rat, 0 ≤ s → s < t → B t - B s < t - s
def margin (B : Rat → Rat) :=
  ∃ m : Rat, 0 < m ∧ ∀ t : Rat, 0 ≤ t → B t - t ≤ B 0 - m*t
def passes (B : Rat → Rat) := ∃ t : Rat, 0 < t ∧ B t < t
def meets (B : Rat → Rat) := ∃ t : Rat, 0 < t ∧ B t = t

def slow (t : Rat) := t + 1/(1+t)

theorem positive {t : Rat} (h : 0 ≤ t) : 0 < 1/(1+t) := by
  apply (Rat.lt_div_iff (show 0 < 1+t by grind)).mpr
  grind

theorem trails (t : Rat) (h : 0 ≤ t) : t < slow t := by
  have := positive h
  unfold slow
  grind

theorem gain : gains slow := by
  intro s t hs st
  have p := positive hs
  have a := Rat.mul_lt_mul_of_pos_left (show 1+s < 1+t by grind) p
  rw [Rat.div_mul_cancel (show 1+s ≠ 0 by grind)] at a
  have b := (Rat.div_lt_iff (show 0 < 1+t by grind)).mpr a
  unfold slow
  grind

theorem forward (s t : Rat) (hs : 0 ≤ s) (st : s < t) : slow s < slow t := by
  have p := positive hs
  have hi : 1/(1+s) ≤ 1 := by
    by_cases h : 1 < 1/(1+s)
    · have := (Rat.lt_div_iff (show 0 < 1+s by grind)).mp h
      grind
    grind
  have k := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ t-s by grind)
  have j := Rat.mul_lt_mul_of_pos_left (show 1 < 1+t by grind)
    (show 0 < t-s by grind)
  have e := Rat.div_mul_cancel (a:=1) (show 1+s ≠ 0 by grind)
  have b : 1/(1+s) - (t-s) < 1/(1+t) := by
    apply (Rat.lt_div_iff (show 0 < 1+t by grind)).mpr
    grind
  unfold slow
  grind

def marks : Nat → Rat
  | 0 => 0
  | n+1 => slow (marks n)

theorem nonneg (n : Nat) : 0 ≤ marks n := by
  induction n with
  | zero =>
    rw [marks]
    grind
  | succ n ih =>
    have g := trails _ ih
    rw [marks]
    grind

theorem escapes (L : Rat) : ∃ n, L < marks n := by
  by_cases hi : ∃ n, L < marks n
  · exact hi
  have bound : ∀ n, marks n ≤ L := by
    intro n
    have : ¬ L < marks n := fun h => hi ⟨n,h⟩
    grind
  have p := nonneg 0
  have k := bound 0
  have pos : 0 < slow (L+1) - (L+1) := by
    have := trails (L+1) (by grind)
    grind
  let d := slow (L+1) - (L+1)
  have lower (n : Nat) : n * d ≤ marks n := by
    induction n with
    | zero =>
      have z := nonneg 0
      grind
    | succ n ih =>
      have h := gain (marks n) (L+1) (nonneg n) (by have := bound n; grind)
      change ((n+1 : Nat) : Rat) * d ≤ slow (marks n)
      rw [Rat.natCast_add]
      unfold d at *
      grind
  obtain ⟨n,hn⟩ := Race.later (L/d)
  have big : L < n * d := (Rat.div_lt_iff pos).mp hn
  have m := lower n
  have l := bound n
  grind

theorem pursuit :
    Catchups id slow marks ∧ gains slow ∧ ¬ passes slow ∧ ¬ meets slow ∧
    ∀ L, ¬ (Approaches marks L ∧ ∀ n, marks n < L) := by
  refine ⟨fun _ => rfl,gain,?_,?_,?_⟩
  · rintro ⟨t,ht,e⟩
    have := trails t (Rat.le_of_lt ht)
    grind
  · rintro ⟨t,ht,e⟩
    have := trails t (Rat.le_of_lt ht)
    grind
  · intro L h
    obtain ⟨n,g⟩ := escapes L
    have := h.2 n
    grind

theorem uniform {B : Rat → Rat} (h : margin B) : passes B := by
  obtain ⟨m,p,b⟩ := h
  obtain ⟨n,k⟩ := Race.later (B 0 / m)
  have w : B 0 < n*m := (Rat.div_lt_iff p).mp k
  have u := Rat.natCast_nonneg (a:=n)
  refine ⟨n+1,by grind,?_⟩
  have j := b (n+1) (by grind)
  grind

theorem no_margin : ¬ margin slow := fun h => pursuit.2.2.1 (uniform h)

/- Without an intermediate value premise this artificial jump separates
passing from meeting. It is a logical control only. -/
def drops (t : Rat) : Rat := if t < 1 then 1 else 1/2

theorem skip : margin drops ∧ passes drops ∧ ¬ meets drops := by
  have h : margin drops := by
    refine ⟨1,by decide,?_⟩
    intro t _
    change drops t - t ≤ 1 - 1*t
    unfold drops
    split <;> grind
  refine ⟨h,uniform h,?_⟩
  rintro ⟨t,_,e⟩
  unfold drops at e
  have low : (1:Rat)/2 < 1 := (Rat.div_lt_iff (by grind)).mpr (by grind)
  split at e <;> grind

theorem affine (r : Race) :
    margin r.slow ∧ meets r.slow ∧ passes r.slow ∧
    Approaches r.stage r.finish ∧ Catchups id r.slow r.stage := by
  have h : margin r.slow := by
    refine ⟨1-r.q,r.slack,?_⟩
    intro t _
    unfold Race.slow
    grind
  have eq : r.slow r.finish = r.finish := by
    have := r.increment r.finish
    grind
  exact ⟨h,⟨r.finish,r.positive,eq⟩,uniform h,r.converges,r.scheduled⟩

end Boundary

/-!
## Related arguments

Can Achilles reach every previous position and pass the slower runner without an available
instant of equality?
-/

namespace Exchange

open Reconstruction

abbrev Scale := Rat → Prop
def Covers (T : Scale) (v : Rat) :=
  ∀ x, T x → 0 < x → ∃ t, T t ∧ t*v = x
def Meet (T : Scale) (B : Rat → Rat) := ∃ t, T t ∧ t = B t

theorem clock (T : Scale) (r : Race) (lead : T r.d)
    (rate : Covers T (1-r.q)) : T r.finish := by
  obtain ⟨t,ht,eq⟩ := rate r.d lead r.lead
  have same : t = r.finish := by
    have b := r.balance
    have s := r.slack
    grind
  exact same ▸ ht

theorem pass_to_meeting (T : Scale) (r : Race) (lead : T r.d)
    (rate : Covers T (1-r.q)) : Meet T r.slow :=
  (r.time_window T).mpr (clock T r lead rate)

theorem all_leads (T : Scale) (q : Rat) (p : 0 < q) (h : q < 1) :
    Covers T (1-q) ↔
      ∀ d, T d → ∀ hd : 0 < d, Meet T (Race.mk d q hd p h).slow := by
  constructor
  · exact fun c d td hd => pass_to_meeting T ⟨d,q,hd,p,h⟩ td c
  · intro u d td hd
    let r : Race := ⟨d,q,hd,p,h⟩
    exact ⟨r.finish,(r.time_window T).mp (u d td hd),r.balance⟩

inductive Mark : Scale
| zero : Mark 0
| unit : Mark 1
| plus {s t : Rat} : Mark s → Mark t → Mark (s+t)
| half {s : Rat} : Mark s → Mark (s/2)

theorem fraction {t : Rat} (h : Mark t) :
    ∃ i j : Nat, t * (3 * (j : Rat) + 1) = i := by
  induction h with
  | zero => exact ⟨0,0,by grind⟩
  | unit => exact ⟨1,0,by grind⟩
  | @plus s t _ _ a b =>
    obtain ⟨i,j,hi⟩ := a
    obtain ⟨k,l,hk⟩ := b
    refine ⟨i*(3*l+1)+k*(3*j+1), 3*j*l+j+l, ?_⟩
    simp only [Rat.natCast_add,Rat.natCast_mul]
    have u := congrArg (fun z : Rat => z * (3*l+1)) hi
    have v := congrArg (fun z : Rat => z * (3*j+1)) hk
    grind
  | @half s _ a =>
    obtain ⟨i,j,hi⟩ := a
    refine ⟨2*i,4*j+1,?_⟩
    simp only [Rat.natCast_add,Rat.natCast_mul]
    grind

theorem missing : ¬Mark (1/3) := by
  intro h
  obtain ⟨i,j,e⟩ := fraction h
  have k : ((3*j+1 : Nat) : Rat) = ((3*i : Nat) : Rat) := by
    simp only [Rat.natCast_add,Rat.natCast_mul]
    grind
  have eq := Rat.natCast_inj.mp k
  omega

def race : Race := ⟨1/4,1/4,by grind,by grind,by grind⟩

theorem at_third : race.finish = 1/3 := by unfold Race.finish race; grind

theorem dyadic (t : Rat) (h : Mark t) : Mark (t/4) := by
  rw [show t/4 = t/2/2 by grind]
  exact .half (.half h)

theorem checkpoint (n : Nat) : Mark (race.stage n) ∧ race.stage n < 1/3 := by
  refine ⟨?_,at_third ▸ race.stage_before_finish n⟩
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [Race.stage, Race.slow]
    change Mark (1/4 + 1/4 * race.stage n)
    rw [show 1/4 * race.stage n = race.stage n / 4 by grind]
    exact .plus (dyadic _ .unit) (dyadic _ ih)

theorem pursuit : Catchups id race.slow race.stage ∧ Approaches race.stage (1/3) ∧
    (∀ n, race.stage n < race.slow (race.stage n)) ∧
    ¬Meet Mark race.slow ∧ (∃ t, Mark t ∧ race.slow t < t) := by
  refine ⟨race.scheduled,at_third ▸ race.converges,?_,?_,1,.unit,?_⟩
  · intro n
    exact (race.before_after _).1.mpr (race.stage_before_finish n)
  · intro h
    exact missing (at_third ▸ (race.time_window Mark).mp h)
  · exact (race.before_after _).2.mpr (by rw [at_third]; grind)

theorem separate : Covers Mark 1 ∧ Covers Mark (1/4) ∧ ¬Covers Mark (1-race.q) := by
  refine ⟨fun x h _ => ⟨x,h,by grind⟩,?_,?_⟩
  · intro x h _
    exact ⟨(x+x)+(x+x),.plus (.plus h h) (.plus h h),by grind⟩
  · intro rate
    exact pursuit.2.2.2.1 (pass_to_meeting Mark race (dyadic _ .unit) rate)

def EqualRows (T : Scale) : Prop :=
  ∀ v, Covers T v → Covers T (v+v)

theorem rows (T : Scale) (half : ∀ t, T t → T (t/2)) :
    EqualRows T ∧ ∀ t v : Rat, t/2*(v+v) = t*v := by
  refine ⟨?_,by intros; grind⟩
  intro v c x tx hx
  obtain ⟨t,ht,e⟩ := c x tx hx
  exact ⟨t/2,half t ht,by grind⟩

theorem equal_control : EqualRows Mark ∧ ¬Meet Mark race.slow :=
  ⟨(rows Mark (fun _ h => .half h)).1,pursuit.2.2.2.1⟩

def MixedRows (T : Scale) : Prop :=
  ∀ u v, Covers T u → Covers T v → Covers T (u+v)

theorem translated (T : Scale) (mixed : MixedRows T)
    (half : Covers T (1/2)) (quarter : Covers T (1/4)) (lead : T race.d) :
    Meet T race.slow := by
  apply pass_to_meeting T race lead
  rw [show 1-race.q = 1/2 + 1/4 by unfold race; grind]
  exact mixed _ _ half quarter

theorem restriction : ¬MixedRows Mark := by
  have half : Covers Mark (1/2) := fun x tx _ => ⟨x+x,.plus tx tx,by grind⟩
  exact fun mix => equal_control.2
    (translated Mark mix half separate.2.1 (dyadic _ .unit))

def later : Race := ⟨3/4,1/4,by grind,by grind,by grind⟩

theorem single : Mark later.d ∧ Meet Mark later.slow ∧ ¬Covers Mark (1-later.q) := by
  have h := dyadic 1 .unit
  have e : later.d = 1/4 + 1/4 + 1/4 := by unfold later; grind
  exact ⟨e.symm ▸ Mark.plus (.plus h h) h,⟨1,.unit,by unfold Race.slow later; grind⟩,
    separate.2.2⟩

def line : Scale := fun t => 0 ≤ t

theorem full (v : Rat) : Covers line v ↔ 0 < v := by
  constructor
  · intro h
    obtain ⟨t,ht,e⟩ := h 1 (by unfold line; grind) (by grind)
    unfold line at ht
    by_cases pos : 0 < v
    · exact pos
    have b := Rat.mul_le_mul_of_nonneg_left (show v ≤ 0 by grind) ht
    grind
  · intro h x _ hx
    refine ⟨x/v,?_,Rat.div_mul_cancel (Rat.ne_of_gt h)⟩
    have pos := (Rat.lt_div_iff h).mpr (show 0*v < x by grind)
    unfold line
    grind

theorem line_test : MixedRows line ∧ Meet line race.slow ∧ ¬Meet line race.jump := by
  have mix : MixedRows line := by
    intro u v a b
    have h := (full _).mp a
    have k := (full _).mp b
    exact (full _).mpr (by grind)
  refine ⟨mix,translated line mix ((full _).mpr (by grind))
    ((full _).mpr (by grind)) (by unfold line race; grind),?_⟩
  rintro ⟨t,_,e⟩
  have lt := race.jumping_race.2.2.2.1 t
  grind

end Exchange

end Philosophy.Arguments.Achilles
end
