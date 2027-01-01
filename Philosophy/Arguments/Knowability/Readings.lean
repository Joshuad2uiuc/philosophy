module

public import Philosophy.Arguments.Knowability.Reconstruction

/-!
# Fitch — The knowability paradox

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Knowability

/-!
## Alternative premises

Whose ignorance can be known, and does learning a fact alone reveal that it was previously
unknown?
-/

namespace Alternatives
open Reconstruction
variable {I W : Type}

/-- Indices can be people, dates, or pairs. The group's scope is held fixed. -/
def report (e : I → Relation W) (G : I → Prop) (p : Assertion W) : Assertion W :=
  fun x => p x ∧ ∀ j, G j → ¬ box (e j) p x

def blocked (e : I → Relation W) (G : I → Prop) (i : I) (x : W) : Prop :=
  ∀ p, ¬ box (e i) (report e G p) x

theorem included (e : I → Relation W) (G : I → Prop) (i : I) (x : W)
    (self : e i x x) (member : G i) : blocked e G i x := by
  intro p h
  exact (h x self).2 i member (fun y hy => (h y hy).1)

/-- Two histories. The designated index distinguishes them. Everyone else
    leaves both open. Each relation is an equivalence. -/
def lamp (i j : I) : Relation Bool := fun x y => j = i → x = y

theorem lamp_s5 (i j : I) : Equivalence (lamp i j) :=
  ⟨fun _ _ => rfl, fun h eq => (h eq).symm,
   fun h k eq => (h eq).trans (k eq)⟩

theorem outsider (G : I → Prop) (i : I) (out : ¬ G i) :
    box (lamp i i) (report (lamp i) G (fun b => b = true)) true := by
  intro y hy
  refine ⟨(hy rfl).symm, ?_⟩
  intro j hj h
  have wrong : false = true := h false (fun eq => False.elim (out (eq ▸ hj)))
  cases wrong

theorem uniform (G : I → Prop) (i : I) :
    (∀ e : I → Relation Bool, (∀ j, Equivalence (e j)) → blocked e G i true) ↔ G i := by
  constructor
  · intro h
    exact Classical.byContradiction fun out =>
      h (lamp i) (lamp_s5 i) _ (outsider G i out)
  · exact fun hi e he => included e G i true ((he i).refl true) hi

/-- A single fixed model may exclude reports for additional reasons.
    The converse uses the full range of predicates, including e i x. -/
theorem local_criterion (e : I → Relation W) (G : I → Prop) (i : I) (x : W) :
    blocked e G i x ↔ ∃ y, e i x y ∧ ∃ j, G j ∧ ∀ z, e j y z → e i x z := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    exact h (e i x) fun y hy => ⟨hy, fun j hj knows => no ⟨y, hy, j, hj, knows⟩⟩
  · rintro ⟨y, hy, j, hj, sub⟩ p h
    exact (h y hy).2 j hj fun z hz => (h z (sub z hz)).1

/-- Distinct people in the same state of complete uncertainty. -/
theorem equally_informed :
    let G := fun j : Bool => j = false
    ¬ G true ∧ blocked (fun _ _ _ => True) G true true :=
  ⟨Bool.noConfusion, (local_criterion _ _ _ _).mpr
    ⟨true, True.intro, false, rfl, fun _ _ => True.intro⟩⟩

/-- Reveal p alone. Inside the report, knowledge still refers to the old frame. -/
def learnsPast (e : Relation W) (x : W) : Prop :=
  ∀ p, moore (box e) p x → box (Time.cut e p) (moore (box e) p) x

theorem observation_criterion (e : Relation W) (x : W) :
    learnsPast e x ↔ ∀ y z, e x y → e x z → z ≠ x → z ≠ y → e y z := by
  constructor
  · intro h y z xy xz zx zy
    let p := fun w => z ≠ w
    have old : moore (box e) p x := ⟨zx, fun k => k z xz rfl⟩
    have new := h p old y ⟨xy, ⟨fun _ => zy, fun _ => zx⟩⟩
    exact Classical.byContradiction fun no => new.2 fun w yw zw => no (zw.symm ▸ yw)
  · intro close p old y keep
    have py := keep.2.mp old.1
    refine ⟨py, fun k => old.2 ?_⟩
    intro z xz
    by_cases zx : z = x
    · exact zx.symm ▸ old.1
    by_cases zy : z = y
    · exact zy.symm ▸ py
    exact k z (close y z keep.1 xz zx zy)

theorem observation_s5 (e : Relation W) (x : W) (he : Equivalence e)
    (p : Assertion W) (old : moore (box e) p x) :
    box (Time.cut e p) (moore (box e) p) x ∧
    ¬ box (Time.cut e p) (moore (box (Time.cut e p)) p) x :=
  ⟨(observation_criterion e x).mpr
      (fun _ _ xy xz _ _ => he.trans (he.symm xy) xz) p old,
   at_point (box_regular _ _ ⟨he.refl x, Iff.rfl⟩) p⟩

open Reconstruction.MNN.Three
open Node

/-- Reuse only the relation from Three as a classical observation model. -/
theorem split_observation :
    (∀ a, ep a a) ∧ (∀ a b c, ep a b → ep b c → ep a c) ∧
    ¬ learnsPast ep x := by
  refine ⟨ref_k, ?_, fun ok => ?_⟩
  · rintro a b c (rfl | h) bc
    · exact bc
    · exact Or.inr h
  · have yz := (observation_criterion ep x).mp ok y z (Or.inr rfl) (Or.inr rfl)
      (by intro eq; cases eq) (by intro eq; cases eq)
    rcases yz with bad | bad <;> cases bad

theorem retained_expert :
    let p := fun a : Node => z ≠ a
    moore (box ep) p x ∧ Time.cut ep p x y ∧ box ep p y ∧
    box (Time.cut ep p) p x ∧ ¬ box (Time.cut ep p) (moore (box ep) p) x := by
  let p := fun a : Node => z ≠ a
  have px : p x := by intro eq; cases eq
  have py : p y := by intro eq; cases eq
  have keep : Time.cut ep p x y := ⟨Or.inr rfl, ⟨fun _ => py, fun _ => px⟩⟩
  have expert : box ep p y := by
    rintro w (eq | bad)
    · exact eq ▸ py
    · cases bad
  exact ⟨⟨px, fun h => h z (Or.inr rfl) rfl⟩, keep, expert,
    fun _ h => h.2.mp px, fun h => (h y keep).2 expert⟩

theorem announce_report :
    let p := fun a : Node => z ≠ a
    let q := moore (box ep) p
    box (Time.cut ep q) q x ∧ ¬ Time.cut ep q x y := by
  have past := retained_expert.1
  exact ⟨(Time.changed_content ep _ x (Or.inr rfl) past).1,
    fun keep => (keep.2.mp past).2 retained_expert.2.2.1⟩

end Alternatives

/-!
## Boundary case

Can a possible inquiry establish that a fact is actually true and actually unknown without
identifying the entire actual history?
-/

namespace Boundary
open Reconstruction

-- Zero designates the actual arrangement. No dates or roster changes.
abbrev Place (A : Type) := A × Nat
variable {A : Type}
def origin (a : A) : Place A := (a, 0)
def actual (q : Assertion (Place A)) : Assertion (Place A) :=
  fun z => q (origin z.1)
def can (e : Relation (Place A)) (a : A) (q : Assertion (Place A)) :=
  ∃ n, box e (actual q) (a, n)
def singles (e : Relation (Place A)) (a : A) (n : Nat) :=
  ∀ z, e (a,n) z → z.1 = a

theorem fixed (e : Relation (Place A)) (a : A) (q : Assertion (Place A))
    (n : Nat) (h : q (origin a)) :
    box e (Scope.frozen (origin a) q) (a,n) := fun _ _ => h

theorem all_reports (e : Relation (Place A)) (a : A) :
    (∀ q, q (origin a) → can e a q) ↔ ∃ n, singles e a n := by
  constructor
  · intro ready
    obtain ⟨n, h⟩ := ready (fun z => z.1 = a) rfl
    exact ⟨n, h⟩
  · rintro ⟨n,h⟩ q hq
    refine ⟨n, ?_⟩
    intro z hz
    unfold actual
    rw [h z hz]
    exact hq

theorem narrow (e : Relation (Place A)) (hr : ∀ z, e z z)
    (q : Assertion (Place A)) (z : Place A) :
    ¬ box e (moore (box e) (actual q)) z :=
  at_point (box_regular e z (hr z)) (actual q)

def covers (e : Relation (Place A)) (a : A) (n : Nat) :=
  ∀ z, e (origin a) z → ∃ y, e (a,n) y ∧ origin y.1 = z

theorem transfer (e : Relation (Place A)) (a : A) (n : Nat) :
    (∀ q, box e (actual q) (a,n) → box e q (origin a)) ↔ covers e a n := by
  constructor
  · intro h
    exact h (fun z => ∃ y, e (a,n) y ∧ origin y.1 = z) (fun y hy => ⟨y,hy,rfl⟩)
  · intro h q known z hz
    obtain ⟨y,hy,rfl⟩ := h z hz
    exact known y hy

theorem restored (e : Relation (Place A)) (a : A) (h : ∀ n, covers e a n)
    (hr : e (origin a) (origin a)) (p : Assertion (Place A)) :
    ¬ can e a (moore (box e) p) := by
  rintro ⟨n, hn⟩
  exact at_point (box_regular e _ hr) p ((transfer e a n).mpr (h n) _ hn)

abbrev StreamBits := Nat → Bool
abbrev Site := Place StreamBits
abbrev Badge := StreamBits → Prop
def agrees (a b : StreamBits) (n : Nat) := ∀ i, i < n → a i = b i
def view (badge : Badge) : Relation Site := fun x y =>
  x.2 = y.2 ∧ agrees x.1 y.1 x.2 ∧ (x.2 = 0 → (badge x.1 ↔ badge y.1))
def bounded (p : Assertion Site) := ∃ n, ∀ a b,
  agrees a b n → p (origin a) → p (origin b)
def report (b : Badge) (p : Assertion Site) := moore (box (view b)) p

theorem s5 (b : Badge) : Equivalence (view b) := by
  refine ⟨fun x => ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩, ?_, ?_⟩
  · rintro x y ⟨e,h,g⟩
    exact ⟨e.symm, fun i hi => (h i (e.symm ▸ hi)).symm, fun h0 => (g (e.trans h0)).symm⟩
  · rintro x y z ⟨e,h,g⟩ ⟨f,j,k⟩
    exact ⟨e.trans f, fun i hi => (h i hi).trans (j i (e ▸ hi)),
      fun h0 => (g h0).trans (k (e.symm.trans h0))⟩

theorem finite_facts (b : Badge) (a : StreamBits) (p : Assertion Site)
    (size : bounded p) (hp : p (origin a)) : can (view b) a p := by
  obtain ⟨n,h⟩ := size
  exact ⟨n, fun z hz => h a z.1 hz.2.1 hp⟩

-- The criterion is local at a. It need not supply one global prefix bound.
theorem report_test (b : Badge) (a : StreamBits) (p : Assertion Site) :
    can (view b) a (report b p) ↔
    ∃ n, ∀ u, agrees a u n → report b p (origin u) := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero =>
      have hk : box (view b) (report b p) (origin a) := by
        rintro ⟨u,t⟩ ht
        have eq : 0 = t := ht.1
        subst t
        exact h (u,0) ht
      exact False.elim (at_point (box_regular _ _ ((s5 b).refl _)) p hk)
    | succ n =>
      exact ⟨n+1, fun u hu => h (u,n+1) ⟨rfl,hu,fun impossible => nomatch impossible⟩⟩
  · rintro ⟨n,h⟩
    exact ⟨n, fun z hz => h z.1 hz.2.1⟩

def bright : StreamBits := fun _ => true
def dark : StreamBits := fun _ => false
def variant (n : Nat) : StreamBits := fun i => decide (i ≤ n)
def lamp : Assertion Site := fun z => z.1 0 = true
def blank : Badge := fun _ => False
def signal : Badge := fun a => a 0 = true ∧ ∃ i, a i = false

theorem prefix_twin (n : Nat) :
    agrees bright (variant n) n ∧ signal (variant n) ∧ variant n ≠ bright := by
  have off : variant n (n+1) = false := by simp [variant]
  refine ⟨fun i hi => (decide_eq_true (Nat.le_of_lt hi)).symm,
    ⟨by simp [variant], n+1,off⟩, ?_⟩
  intro eq
  rw [eq] at off
  cases off

theorem lamp_bound : bounded lamp := by
  refine ⟨1, ?_⟩
  intro a u h hp
  exact (h 0 (by decide)).symm.trans hp

theorem blind (b : Badge) (eq : b bright ↔ b dark) :
    report b lamp (origin bright) ∧
    ¬ box (view b) (actual (report b lamp)) (origin bright) ∧
    ¬ (∀ q, q (origin bright) → can (view b) bright q) := by
  have hd : view b (origin bright) (origin dark) :=
    ⟨rfl, fun i h => False.elim (Nat.not_lt_zero i h), fun _ => eq⟩
  refine ⟨⟨rfl, fun hk => Bool.noConfusion (hk _ hd)⟩,
    fun hk => Bool.noConfusion (hk _ hd).1, ?_⟩
  intro h
  obtain ⟨n, hn⟩ := (all_reports _ _).mp h
  cases n with
  | zero => exact Bool.noConfusion (congrFun (hn _ hd) 0)
  | succ n =>
    exact (prefix_twin (n+1)).2.2 (hn (variant (n+1),n+1)
      ⟨rfl,(prefix_twin (n+1)).1, fun impossible => nomatch impossible⟩)

theorem positive :
    bounded (report blank lamp) ∧
    box (view blank) (actual (report blank lamp)) (bright,1) ∧
    ¬ box (view blank) (report blank (actual lamp)) (bright,1) ∧
    ¬ (∀ q, q (origin bright) → can (view blank) bright q) := by
  have extend (u : StreamBits) (hu : u 0 = true) : report blank lamp (origin u) :=
    ⟨hu, fun hk => Bool.noConfusion (hk (origin dark)
      ⟨rfl, fun i h => False.elim (Nat.not_lt_zero i h), fun _ => Iff.rfl⟩)⟩
  exact ⟨⟨1,fun _ u h hp => extend u ((h 0 (by decide)).symm.trans hp.1)⟩,
    fun z hz => extend z.1 (hz.2.1 0 (by decide)).symm,
    narrow _ (s5 blank).refl lamp _, (blind blank Iff.rfl).2.2⟩

theorem negative :
    report signal lamp (origin bright) ∧
    can (view signal) bright lamp ∧
    ¬ can (view signal) bright (report signal lamp) ∧
    ¬ bounded (report signal lamp) := by
  have eq : signal bright ↔ signal dark := by simp [signal,bright,dark]
  have holds := (blind signal eq).1
  have fails : ¬ can (view signal) bright (report signal lamp) := by
    intro hc
    obtain ⟨n,h⟩ := (report_test _ _ _).mp hc
    have unknown := (h (variant n) (prefix_twin n).1).2
    exact unknown (fun _ hz => ((hz.2.2 rfl).mp (prefix_twin n).2.1).1)
  exact ⟨holds, finite_facts _ _ _ lamp_bound rfl, fails,
    fun h => fails (finite_facts _ _ _ h holds)⟩

-- Sufficient safeguard. Let actual background information itself be finitely settled.
theorem safeguard (b : Badge) (p : Assertion Site)
    (hb : bounded (fun z => b z.1)) (hp : bounded p) :
    bounded (report b p) := by
  obtain ⟨m,h⟩ := hb
  obtain ⟨n,g⟩ := hp
  refine ⟨max m n, ?_⟩
  intro a u ha hq
  have eq : b a ↔ b u :=
    ⟨h a u (fun i hi => ha i (Nat.lt_of_lt_of_le hi (Nat.le_max_left m n))),
      h u a (fun i hi => (ha i (Nat.lt_of_lt_of_le hi (Nat.le_max_left m n))).symm)⟩
  refine ⟨g a u (fun i hi => ha i (Nat.lt_of_lt_of_le hi (Nat.le_max_right m n))) hq.1, ?_⟩
  intro hk
  apply hq.2
  intro z hz
  exact hk z ⟨hz.1, fun i hi => False.elim (Nat.not_lt_zero i hi),
    fun _ => eq.symm.trans (hz.2.2 rfl)⟩

theorem original (b : Badge) (a : StreamBits) (d : Relation Site)
    (unk : report b lamp (origin a)) :
    Unknowable d (box (view b)) (origin a) ∧ ¬ KP d (box (view b)) (origin a) := by
  have u := from_ignorance (d := d) (x := origin a) (k := box (view b))
    (fun z _ => box_regular _ z ((s5 b).refl z)) ⟨lamp,unk⟩
  refine ⟨u, ?_⟩
  obtain ⟨p,hp,no⟩ := u
  exact fun know => no (know p hp)

-- Return after review. The probe retains the actual signal.
def keep (b : Badge) : Relation Site := fun x y =>
  view b x y ∧ (b x.1 ↔ b y.1)

theorem retaining (b : Badge) (a : StreamBits) (p : Assertion Site)
    (hp : bounded p) (hq : report b p (origin a)) :
    can (keep b) a (report b p) := by
  obtain ⟨n,hn⟩ := finite_facts b a p hp hq.1
  refine ⟨n, ?_⟩
  intro y hy
  refine ⟨hn y hy.1, ?_⟩
  intro hk
  apply hq.2
  intro z hz
  exact hk z ⟨hz.1, fun i hi => False.elim (Nat.not_lt_zero i hi),
    fun _ => hy.2.symm.trans (hz.2.2 rfl)⟩

theorem reversal :
    (∀ z, keep signal z z) ∧
    can (keep signal) bright (report signal lamp) ∧
    ¬ can (view signal) bright (report signal lamp) :=
  ⟨fun z => ⟨(s5 signal).refl z,Iff.rfl⟩, retaining _ _ _ lamp_bound negative.1,
    negative.2.2.1⟩

end Boundary

/-!
## Related arguments

Does excluding the report of one’s ignorance save restricted knowability from Fitch’s argument?
-/

namespace Exchange

open Reconstruction

variable {W : Type} {k : Operator W} {x : W} {d : Relation W}
  {p t : Assertion W}

def guardOf (K : Operator W) (q s : Assertion W) : Assertion W :=
  both q fun y => K q y → s y

-- Semantic surrogate for consistency. Comparison class may exceed accessible destinations.
def admitQ (c : Assertion W) (K : Operator W) (q : Assertion W) : Prop :=
  ∃ y, c y ∧ K q y

def restricted (c : Assertion W) (D : Relation W) (K : Operator W) (w : W) : Prop :=
  ∀ q, admitQ c K q → q w → dia D (K q) w

variable {c : Assertion W}

theorem baseline (h : AtTargets d k x) (i : moore k p x) :
    Unknowable d k x ∧ ¬KP d k x :=
  ⟨from_ignorance h ⟨p,i⟩, fun kp => i.2 (collapse h kp p i.1)⟩

theorem excluded_report (h : ∀ y, c y → Regular k y) :
    ¬admitQ c k (moore k p) :=
  fun ⟨y,cy,a⟩ => at_point (h y cy) p a

theorem extract (reg : Regular k x) (kn : k (guardOf k p t) x) : t x :=
  (reg.1 _ kn).2 (reg.2 p _ kn).1

theorem story {r : Relation W} (hp : box r p x) (ht : box r t x) :
    box r (guardOf (box r) p t) x :=
  fun y hy => ⟨hp y hy, fun _ => ht y hy⟩

theorem attack (reg : AtTargets d k x) (rigid : ∀ y, d x y → (t y ↔ t x))
    (a : admitQ c k (guardOf k p t)) (b : admitQ c k (guardOf k p (deny t)))
    (rule : restricted c d k x) : p x → ¬¬k p x := by
  intro hp u
  obtain ⟨y,dy,ky⟩ := rule _ a ⟨hp, fun h => (u h).elim⟩
  obtain ⟨z,dz,kz⟩ := rule _ b ⟨hp, fun h => (u h).elim⟩
  exact extract (reg z dz) kz ((rigid z dz).mpr ((rigid y dy).mp (extract (reg y dy) ky)))

theorem reply (reg : ∀ y, c y → Regular k y)
    (fixed : ∀ y, c y → (t y ↔ t x)) :
    ¬ (admitQ c k (guardOf k p t) ∧ admitQ c k (guardOf k p (deny t))) := by
  rintro ⟨⟨y,cy,ky⟩,⟨z,cz,kz⟩⟩
  exact extract (reg z cz) kz ((fixed z cz).mpr ((fixed y cy).mp (extract (reg y cy) ky)))

inductive Scene | a | b | u | v deriving DecidableEq
open Scene
def pottery (s : Scene) := s ≠ b
def even (s : Scene) := s ≠ v
def blur (s : Scene) := s = a ∨ s = b
def see (s z : Scene) := s = z ∨ (blur s ∧ blur z)
abbrev knows := box see
def allS : Assertion Scene := fun _ => True
def fixedD : Relation Scene := fun _ => even
def openD : Relation Scene := fun _ _ => True
def localD : Relation Scene := fun _ => blur

theorem regular (s : Scene) : Regular knows s := box_regular _ _ (.inl rfl)

theorem ignorant : moore knows pottery a ∧ ¬KP fixedD knows a := by
  have i : moore knows pottery a :=
    ⟨by simp [pottery], fun h => h b (.inr ⟨.inl rfl,.inr rfl⟩) rfl⟩
  exact ⟨i,(baseline (d := fixedD) (fun y _ => regular y) i).2⟩

theorem informed (s : Scene) (h : ¬blur s) : OP knows s := by
  intro q hq y r
  rcases r with r|⟨r,_⟩
  · exact r ▸ hq
  · exact (h r).elim

theorem stories : admitQ even knows (guardOf knows pottery even) ∧
    admitQ allS knows (guardOf knows pottery (deny even)) := by
  have ku := informed u (by simp [blur])
  have kv := informed v (by simp [blur])
  exact ⟨⟨u, by simp [even], story (ku _ (by simp [pottery])) (ku _ (by simp [even]))⟩,
    ⟨v, trivial, story (kv _ (by simp [pottery])) (kv _ (fun h => h rfl))⟩⟩

theorem same_count : restricted even fixedD knows a ∧
    ¬admitQ even knows (guardOf knows pottery (deny even)) ∧
    ¬restricted allS fixedD knows a := by
  refine ⟨fun _ h _ => h, fun h => reply (x := a) (fun y _ => regular y)
    (fun y h => ⟨fun _ => by simp [even],fun _ => h⟩) ⟨stories.1,h⟩, ?_⟩
  intro rule
  have a₁ : admitQ allS knows (guardOf knows pottery even) := by
    obtain ⟨y,_,h⟩ := stories.1
    exact ⟨y,trivial,h⟩
  exact attack (x := a) (t := even) (fun y _ => regular y)
    (fun y h => ⟨fun _ => by simp [even],fun _ => h⟩) a₁ stories.2 rule ignorant.1.1 ignorant.1.2

theorem mobile : restricted allS openD knows a ∧
    ¬dia openD (knows (moore knows pottery)) a :=
  ⟨fun _ h _ => h, impossible (fun y _ => regular y) _⟩

theorem blocked : ¬restricted even localD knows a ∧
    admitQ even knows (guardOf knows pottery even) ∧ ¬dia localD (knows pottery) a := by
  have fail : ¬dia localD (knows pottery) a :=
    fun ⟨y,h,kp⟩ => kp b (.inr ⟨h,.inr rfl⟩) rfl
  refine ⟨?_,stories.1,fail⟩
  intro h
  obtain ⟨y,hy,ky⟩ := h _ stories.1 ⟨ignorant.1.1,fun _ => by simp [even]⟩
  exact fail ⟨y,hy,((regular y).2 pottery _ ky).1⟩

theorem expert : restricted allS fixedD knows u ∧ OP knows u :=
  let op := informed u (by simp [blur])
  ⟨fun q _ h => ⟨u, by simp [fixedD,even], op q h⟩,op⟩

variable {r : Relation W} {z : W}

theorem padding (ref : ∀ y, r y y) (rigid : ∀ y, d x y → t y)
    (cz : c z) (opp : box r (deny t) z) (rule : restricted c d (box r) x) :
    ∀ y, r x y → y = x ∨ r z y := by
  let q : Assertion W := fun y => y = x ∨ r z y
  obtain ⟨y,dy,hy⟩ := rule q ⟨z,cz,fun _ h => .inr h⟩ (.inl rfl)
  rcases hy y (ref y) with h|h
  · subst y
    exact hy
  · exact (opp y h (rigid y dy)).elim

theorem criterion (ref : ∀ y, r y y) (rigid : ∀ y, d x y → t y)
    (tx : t x) (cz : c z) (opp : box r (deny t) z)
    (rule : restricted c d (box r) x) : OP (box r) x ↔ box r t x := by
  refine ⟨fun op => op _ tx,?_⟩
  intro kt q hq y ry
  rcases padding ref rigid cz opp rule y ry with h|h
  · exact h.symm ▸ hq
  · exact (opp y h (kt y ry)).elim

theorem equivalence_case (eq : Equivalence r) (rigid : ∀ y, d x y → t y)
    (tx : t x) (cz : c z) (opp : box r (deny t) z)
    (rule : restricted c d (box r) x) : OP (box r) x := by
  intro q hq y ry
  rcases padding eq.refl rigid cz opp rule y ry with h|h
  · exact h.symm ▸ hq
  · exact (opp x (eq.trans h (eq.symm ry)) tx).elim

def weak (s y : Bool) := s = false ∨ y = true
def here (s : Bool) := s = false

theorem nonsymmetric :
    (∀ s, weak s s) ∧ (∀ s y w, weak s y → weak y w → weak s w) ∧
    box weak (deny here) true ∧
    restricted (fun _ => True) (fun _ => here) (box weak) false ∧
    moore (box weak) here false ∧ ¬KP (fun _ => here) (box weak) false := by
  have ref : ∀ s, weak s s := by intro s; cases s <;> simp [weak]
  have i : moore (box weak) here false := ⟨rfl,fun h => Bool.noConfusion (h true (.inl rfl))⟩
  refine ⟨ref,?_,?_,?_,i,(baseline (d := fun _ => here)
    (fun y _ => box_regular _ _ (ref y)) i).2⟩
  · intro s y w h g
    rcases h with h|h
    · exact .inl h
    · subst y
      simpa [weak] using Or.inr (a := s = false) (show w = true by simpa [weak] using g)
  · intro y h hy
    simp [here] at hy
    subst y
    simp [weak] at h
  · rintro q ⟨s,_,kq⟩ h
    refine ⟨false,rfl,?_⟩
    intro y _
    cases y
    · exact h
    · exact kq true (.inr rfl)

end Exchange

end Philosophy.Arguments.Knowability
end
