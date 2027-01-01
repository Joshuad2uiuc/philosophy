module

public import Philosophy.Arguments.Induction.Reconstruction

/-!
# Hume — Induction

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Induction

/-!
## Alternative premises

Can a local license for the next loaf be distinguished from assuming the forecast itself?
-/

namespace Alternatives
open Reconstruction Reconstruction.Bread

-- The second coordinate records a candidate material fact, distinct from
-- nourishment. All combinations are admitted to test entailments.
abbrev Case := World × Bool
def observed (n : Nat) : Claim Case := fun w => E n w.1
def target (n : Nat) : Claim Case := fun w => Forecast n w.1
def material : Claim Case := fun w => w.2 = true
def grant : Claim Case := fun _ => True
def rule (n : Nat) (l : Claim Case) : Scheme Case where
  Rule := Unit
  input := fun _ => observed n
  output := fun _ => target n
  license := fun _ => l

def atWorld (n : Nat) (l : Claim Case) (w : Case) :=
  LicensedAt (rule n l) (observed n) w (target n)

theorem external_iff (n : Nat) (l : Claim Case) (w : Case) :
    atWorld n l w ↔ observed n w ∧ l w := by
  constructor
  · rintro ⟨he, a, ok⟩
    have gap : ¬ Entails (observed n) (target n) :=
      fun h => (change n).2.2.1 (h (changeAt n, true) (change n).1)
    obtain ⟨r, hr, _⟩ := a.first_jump gap
    exact ⟨he, ok r hr⟩
  · rintro ⟨he, hl⟩
    exact ⟨he, Raw.project (s := rule n l) () .given, fun _ _ => hl⟩

-- Hold the history and even the next success fixed. Compare two licenses.
theorem initial (n : Nat) :
    ∃ h, E n h ∧ Forecast n h ∧ ¬ UP h ∧
      atWorld n (target n) (h, true) ∧ atWorld n material (h, true) ∧
      ¬ atWorld n material (h, false) := by
  obtain ⟨h, he, hp, hu⟩ := forecast_weaker n
  exact ⟨h, he, hp, hu, (external_iff ..).mpr ⟨he, hp⟩,
    (external_iff ..).mpr ⟨he, rfl⟩,
    fun hw => Bool.false_ne_true ((external_iff ..).mp hw).2⟩

def inputs (n : Nat) (w : Case) : (Fin (n+2) → Bool) × Bool :=
  (fun i => w.1 i.val, w.2)
def prior (n : Nat) (l : Claim Case) :=
  ∀ x y, inputs n x = inputs n y → (l x ↔ l y)
def screened (n : Nat) (l : Claim Case) (w : Case) :=
  prior n l ∧ atWorld n l w

theorem factors (n : Nat) (l : Claim Case) :
    prior n l ↔ ∃ f : Claim ((Fin (n+2) → Bool) × Bool), ∀ w, l w ↔ f (inputs n w) := by
  constructor
  · intro inv
    refine ⟨fun a => ∃ x, inputs n x = a ∧ l x, fun w => ⟨fun h => ⟨w, rfl, h⟩, ?_⟩⟩
    rintro ⟨x, eq, hx⟩
    exact (inv x w eq).mp hx
  · rintro ⟨f, hf⟩ x y eq
    rw [hf x, hf y, eq]

private theorem inputs_agree (n : Nat) (x : Case) (he : observed n x) :
    inputs n x = inputs n (changeAt n, x.2) := by
  refine Prod.ext ?_ rfl
  funext i
  exact (he i i.isLt).trans ((change n).1 i i.isLt).symm

theorem revision (n : Nat) :
    (∀ w, ¬ screened n (target n) w) ∧
    (∃ h, Forecast n h ∧ ¬ UP h ∧ screened n material (h, true) ∧
      ¬ screened n material (h, false)) ∧
    ¬ Ground (rule n material) (observed n) (target n) := by
  obtain ⟨h, he, hp, hu, _, yes, no⟩ := initial n
  refine ⟨?_, ⟨h, hp, hu, ⟨?_, yes⟩, fun h' => no h'.2⟩, ?_⟩
  · intro _ hs
    exact (change n).2.2.1 ((hs.1 _ _ (inputs_agree n (h, true) he)).mp hp)
  · intro x y eq
    have hxy := congrArg Prod.snd eq
    exact iff_of_eq (congrArg (fun b => b = true) hxy)
  · intro g
    have hr : ReliableAt (rule n material) (changeAt n, false) :=
      fun _ _ hl => False.elim (Bool.false_ne_true hl)
    exact (change n).2.2.1 (g.local_sound (w := (changeAt n, false)) (change n).1 hr)

-- Every admitted instance has a twin where the very same forecast fails.
theorem fallible (n : Nat) (l : Claim Case) (x : Case) (ok : screened n l x) :
    ∃ y, inputs n x = inputs n y ∧ screened n l y ∧ ¬ target n y := by
  obtain ⟨he, hl⟩ := (external_iff ..).mp ok.2
  have eq := inputs_agree n x he
  exact ⟨_, eq, ⟨ok.1, (external_iff ..).mpr ⟨(change n).1, (ok.1 _ _ eq).mp hl⟩⟩,
    (change n).2.2.1⟩

theorem irrelevant (n : Nat) :
    screened n grant (changeAt n, false) ∧ ¬ target n (changeAt n, false) ∧
    Ground (rule n grant) (observed n) (target n) := by
  exact ⟨⟨fun _ _ _ => Iff.rfl, (external_iff ..).mpr ⟨(change n).1, trivial⟩⟩,
    (change n).2.2.1, Ground.project (s := rule n grant) ()
    (.of_entails fun _ h => h) (.of_entails fun _ _ => trivial)⟩

end Alternatives

/-!
## Boundary case

What is repeated when a hundred similar trials carry more weight than one?
-/

namespace Boundary
open Reconstruction

structure Count where
  yes : Nat
  no : Nat

def surplus (c : Count) := c.yes - c.no
def ahead (a b : Count) := b.yes * a.no < a.yes * b.no
def tied (a b : Count) := b.yes * a.no = a.yes * b.no

theorem first_pass :
    tied ⟨1,0⟩ ⟨100,0⟩ ∧ surplus ⟨1,0⟩ < surplus ⟨100,0⟩ ∧
    ahead ⟨100,1⟩ ⟨100,50⟩ ∧ surplus ⟨100,50⟩ < surplus ⟨100,1⟩ := by
  unfold ahead tied surplus
  decide

theorem mixed :
    tied ⟨2,1⟩ ⟨100,50⟩ ∧ surplus ⟨2,1⟩ < surplus ⟨100,50⟩ ∧
    ahead ⟨9,1⟩ ⟨100,50⟩ ∧ surplus ⟨9,1⟩ < surplus ⟨100,50⟩ := by
  unfold ahead tied surplus
  decide

theorem direction (c : Count) : ahead c ⟨1,1⟩ ↔ 0 < surplus c := by
  simp [ahead, surplus]
  omega

def credited (register cites : List Nat) :=
  register.filter fun id => decide (id ∈ cites)

theorem provenance (register a b : List Nat) (same : ∀ i, i ∈ a ↔ i ∈ b) :
    credited register a = credited register b := by
  unfold credited
  simp only [same]

theorem order (register a b : List Nat) (h : a.Perm b) :
    credited register a = credited register b :=
  provenance register a b fun _ => h.mem_iff

theorem copies (n : Nat) :
    (List.replicate (n + 1) 0).length = (List.range (n + 1)).length ∧
    credited (List.range (n + 1)) (List.replicate (n + 1) 0) = [0] ∧
    credited (List.range (n + 1)) (List.range (n + 1)) = List.range (n + 1) := by
  refine ⟨by simp, ?_, List.filter_eq_self.mpr (by simp)⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [credited, List.mem_replicate] at ih ⊢
    rw [List.range_succ, List.filter_append, ih]
    simp

def scale (k : Nat) (c : Count) : Count := ⟨k*c.yes,k*c.no⟩

theorem refinement (k : Nat) (c : Count) :
    tied c (scale (k+1) c) ∧ surplus (scale (k+1) c) = (k+1) * surplus c := by
  simp [tied, scale, surplus, Nat.sub_mul, Nat.mul_left_comm, Nat.mul_comm]

theorem spinner :
    tied ⟨2,1⟩ ⟨4,2⟩ ∧ surplus ⟨2,1⟩ < surplus ⟨4,2⟩ ∧
    ¬ ∃ f : Count → Nat, (∀ c, f c = f (scale 2 c)) ∧ f ⟨2,1⟩ < f ⟨4,2⟩ := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨f,h,m⟩
  exact (Nat.ne_of_lt m) (h ⟨2,1⟩)

open Bread

def seen (w : World) (xs : List Nat) : Count :=
  ⟨(xs.filter w).length, xs.length - (xs.filter w).length⟩

theorem fresh (n : Nat) (w : World) (h : E n w) :
    let ids := List.range (n+2)
    let many := seen w (credited ids ids)
    let one := seen w (credited ids (List.replicate (n+2) 0))
    tied one many ∧ surplus one < surplus many := by
  have yes : (List.range (n+2)).filter w = List.range (n+2) :=
    List.filter_eq_self.mpr fun i hi => h i (List.mem_range.mp hi)
  have first := h 0 (by omega)
  obtain ⟨_,a,b⟩ := copies (n+1)
  dsimp only
  rw [a,b]
  simp [seen, yes, first, surplus, tied]

theorem return_to_bread (n : Nat) :
    (∃ w, E n w ∧ ¬ Forecast n w ∧
      surplus (seen w (List.range (n+2))) = n+2) ∧
    ¬ Ground (scheme n) (E n) (Forecast n) ∧
    ∃ w, E n w ∧ Forecast n w ∧ ¬ UP w := by
  obtain ⟨he,_,hn,_⟩ := change n
  refine ⟨⟨changeAt n,he,hn,?_⟩,(bread_dilemma n).2,forecast_weaker n⟩
  have yes : (List.range (n+2)).filter (changeAt n) = List.range (n+2) :=
    List.filter_eq_self.mpr fun i hi => he i (List.mem_range.mp hi)
  simp [surplus, seen, yes]

theorem registry :
    credited [0,0] [0] = [0,0] ∧
    (∀ register cites, register.Nodup → (credited register cites).Nodup) ∧
    (∀ n, (List.range n).Nodup) := by
  exact ⟨rfl, fun _ _ h => h.filter _, fun _ => List.nodup_range⟩

end Boundary

/-!
## Related arguments

Does a mutually supported set of material facts answer Hume’s demand for a reason to expect the
next loaf to nourish?
-/

namespace Exchange
open Reconstruction Reconstruction.Bread

theorem original (n : Nat) :
    ¬ Ground (scheme n) (E n) UP ∧ ¬ Ground (scheme n) (E n) (Forecast n) :=
  hume (fun _ _ _ _ h => h.2) ⟨_,(change n).1,(change n).2.2.2⟩
    (fun h => (change n).2.2.1 (h _ (change n).1))

structure Lab (O : Type) where
  loaves : World
  obs : O
  process : Bool
  calibration : Bool

variable {O : Type}

inductive Link where | forecast | process | calibration
  deriving DecidableEq
open Link

def requires : Link → Link
  | forecast => process
  | process => calibration
  | calibration => process

def output (n : Nat) (side : Bool) : Link → Claim (Lab O)
  | forecast => fun w => w.loaves (n+2) = side
  | process => fun w => w.process = side
  | calibration => fun w => w.calibration = side

def allLater : Claim (Lab O) := fun w => UP w.loaves

def evidence (n : Nat) (d : Claim O) : Claim (Lab O) :=
  fun w => E n w.loaves ∧ d w.obs

def arch (n : Nat) (side : Bool) (a b : Claim O) : Scheme (Lab O) where
  Rule := Link
  input
    | forecast => fun w => E n w.loaves
    | process => fun w => a w.obs
    | calibration => fun w => b w.obs
  output := output n side
  license := fun r => output n side (requires r)

def exampleStream (n : Nat) (s : Bool) := if s then steady else changeAt n

theorem history (n : Nat) (s : Bool) :
    E n (exampleStream n s) ∧ exampleStream n s (n+2) = s := by
  cases s
  · exact ⟨(change n).1,by simp [exampleStream,changeAt]⟩
  exact ⟨(regular n).1,rfl⟩

theorem diversity (n : Nat) (s : Bool) (a b d : Claim O) (live : ∃ o, d o) :
    ¬ CommonLicense (arch n s a b) (evidence n d) allLater ∧
    ¬ Ground (arch n s a b) (evidence n d) allLater ∧
    ¬ Ground (arch n s a b) (evidence n d) (output n s forecast) := by
  obtain ⟨o,h⟩ := live
  have gap : ¬ Entails (evidence n d) (output n s forecast) := by
    intro e
    have z : exampleStream n (!s) (n+2) = s :=
      e ⟨_,o,s,s⟩ ⟨(history n (!s)).1,h⟩
    rw [(history ..).2] at z
    cases s <;> cases z
  have closed : ∀ p, Ground (arch n s a b) (evidence n d) p ↔ Entails (evidence n d) p := by
    apply no_amplification_iff.mpr
    intro r _ cert
    have impossible := cert ⟨steady,o,!s,!s⟩ ⟨(regular n).1,h⟩
    change Link at r
    cases r <;> cases s <;> cases impossible
  refine ⟨?_,?_,fun g => gap ((closed _).mp g)⟩
  · intro c
    exact (change n).2.2.2 (c forecast (fun _ e => e.1) gap
      ⟨changeAt n,o,s,s⟩ ⟨⟨(change n).1,h⟩,rfl⟩)
  intro g
  exact (change n).2.2.2 ((closed _).mp g ⟨changeAt n,o,s,s⟩ ⟨(change n).1,h⟩)

theorem check_use {W : Type} {s : Scheme W} {e q : Claim W} (t : Raw s e q) (w : W)
    (ev : e w) (ok : ∀ r ∈ t.uses, s.input r w → s.output r w) : q w := by
  induction t with
  | given => exact ev
  | deduce _ f ih => exact f w (ih ok)
  | both _ _ l r => exact ⟨l (fun i h => ok i (List.mem_append.mpr (.inl h))),
      r (fun i h => ok i (List.mem_append.mpr (.inr h)))⟩
  | project r _ ih => exact ok r List.mem_cons_self (ih (fun i h => ok i (List.mem_cons_of_mem _ h)))

def except (n : Nat) (s : Bool) (o : O) (r : Link) : Lab O :=
  ⟨exampleStream n (if r = forecast then !s else s),o,
    if r = process then !s else s,if r = calibration then !s else s⟩

theorem distinguish (n : Nat) (s : Bool) (o : O) (r i : Link) :
    output n s i (except n s o r) ↔ i ≠ r := by
  cases i <;> cases r <;> cases s <;> simp [output,except,(history ..).2]

theorem demanded {n : Nat} {s : Bool} {a b d : Claim O} (r : Link)
    (t : Raw (arch n s a b) (evidence n d) (output n s r))
    (o : O) (h : d o) :
    r ∈ t.uses ∧ (arch n s a b).input r (except n s o r) := by
  apply Classical.byContradiction
  intro no
  have start : evidence n d (except n s o r) := ⟨(history ..).1,h⟩
  apply ((distinguish n s o r r).mp _) rfl
  apply check_use t _ start
  intro i used input
  apply (distinguish n s o r i).mpr
  intro eq
  subst i
  exact no ⟨used,input⟩

theorem reciprocity (n : Nat) (s : Bool) (a b d : Claim O) (live : ∃ o, d o) :
    Defended (arch n s a b) (evidence n d) (output n s forecast) ↔
      Entails d a ∧ Entails d b := by
  obtain ⟨o,ho⟩ := live
  constructor
  · rintro ⟨pool,h,step⟩
    obtain ⟨f,ok⟩ := step _ h
    obtain ⟨x,xok⟩ := step _ (ok forecast (demanded forecast f o ho).1)
    obtain ⟨y,_⟩ := step _ (xok process (demanded process x o ho).1)
    exact ⟨fun i hi => (demanded process x i hi).2,fun i hi => (demanded calibration y i hi).2⟩
  rintro ⟨left,right⟩
  refine ⟨fun p => ∃ j, p = output n s j,⟨forecast,rfl⟩,?_⟩
  rintro _ ⟨r,rfl⟩
  have ready : Entails (evidence n d) ((arch n s a b).input r) := by
    cases r
    · exact fun _ h => h.1
    · exact fun _ h => left _ h.2
    exact fun _ h => right _ h.2
  exact ⟨Raw.project (s := arch n s a b) (e := evidence n d) r (.deduce .given ready),fun i _ => ⟨requires i,rfl⟩⟩

theorem beyond (n : Nat) (s : Bool) (a b d : Claim O) (live : ∃ o, d o) :
    ¬ Defended (arch n s a b) (evidence n d) allLater := by
  rintro ⟨pool,start,step⟩
  obtain ⟨t,_⟩ := step _ start
  obtain ⟨o,h⟩ := live
  have model : ∃ w, E n w ∧ w (n+2) = s ∧ ¬ UP w := by
    cases s
    · exact ⟨changeAt n,(change n).1,(history n false).2,(change n).2.2.2⟩
    exact forecast_weaker n
  obtain ⟨u,he,yes,no⟩ := model
  apply no
  apply check_use t ⟨u,o,s,s⟩ ⟨he,h⟩
  intro r _ _
  change Link at r
  cases r
  · exact yes
  · rfl
  rfl

theorem gap (n : Nat) (s : Bool) (a b d : Claim O) (live : ∃ o, d o)
    (ea : Entails d a) (eb : Entails d b) :
    Defended (arch n s a b) (evidence n d) (output n s forecast) ∧
    ¬ (∀ q, Defended (arch n s a b) (evidence n d) q →
      Ground (arch n s a b) (evidence n d) q) := by
  have h := (reciprocity n s a b d live).mpr ⟨ea,eb⟩
  exact ⟨h,fun bridge => (diversity n s a b d live).2.2 (bridge _ h)⟩

theorem local_fact (n : Nat) (s : Bool) (a b d : Claim O) (w : Lab O)
    (given : evidence n d w) :
    LicensedAt (arch n s a b) (evidence n d) w (output n s forecast) ↔ w.process = s := by
  constructor
  · rintro ⟨_,t,ok⟩
    exact ok forecast (demanded forecast t w.obs given.2).1
  intro fact
  refine ⟨given,Raw.project (s := arch n s a b) (e := evidence n d) forecast
    (.deduce .given (fun _ e => e.1)),?_⟩
  intro r h
  simp [Raw.uses] at h
  change Link at r
  have hr : r = forecast := List.mem_singleton.mp h
  subst r
  exact fact

abbrev Test := Bool × Bool
def aTest : Claim Test := fun x => x.1
def bTest : Claim Test := fun x => x.2
def both : Claim Test := With aTest bTest
def noneSeen : Claim Test := fun _ => True
def backs (n : Nat) (s : Bool) (d : Claim Test) :=
  Defended (arch n s aTest bTest) (evidence n d) (output n s forecast)

theorem take_away (n : Nat) (s : Bool) :
    backs n s both ∧ ¬ backs n s aTest ∧ ¬ backs n s bTest ∧ ¬ backs n s noneSeen ∧
    Defended (arch n s noneSeen noneSeen) (evidence n noneSeen) (output n s forecast) := by
  refine ⟨(reciprocity _ _ _ _ _ ⟨(true,true),rfl,rfl⟩).mpr ⟨fun _ h => h.1,fun _ h => h.2⟩,
    ?_,?_,?_,(reciprocity _ _ _ _ _ ⟨(true,true),trivial⟩).mpr ⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩
  · intro ok
    exact Bool.noConfusion (((reciprocity n s aTest bTest aTest
      ⟨(true,false),rfl⟩).mp ok).2 (true,false) rfl)
  · intro ok
    exact Bool.noConfusion (((reciprocity n s aTest bTest bTest
      ⟨(false,true),rfl⟩).mp ok).1 (false,true) rfl)
  intro ok
  exact Bool.noConfusion (((reciprocity n s aTest bTest noneSeen
    ⟨(false,false),trivial⟩).mp ok).1 (false,false) trivial)

theorem crossed (n : Nat) :
    (∃ w : Lab Test, LicensedAt (arch n true aTest bTest) (evidence n noneSeen) w
      (output n true forecast) ∧ w.calibration = false ∧ ¬ backs n true noneSeen ∧
      ¬ Forecast n w.loaves) ∧
    (∃ w : Lab Test, evidence n both w ∧ backs n true both ∧
      ¬ LicensedAt (arch n true aTest bTest) (evidence n both) w (output n true forecast)) := by
  refine ⟨⟨⟨changeAt n,(false,false),true,false⟩,
    (local_fact _ _ _ _ _ _ ⟨(change n).1,trivial⟩).mpr rfl,rfl,(take_away n true).2.2.2.1,
    (change n).2.2.1⟩,⟨⟨steady,(true,true),false,true⟩,⟨(regular n).1,rfl,rfl⟩,
    (take_away n true).1,?_⟩⟩
  intro l
  exact Bool.noConfusion ((local_fact _ _ _ _ _ _ l.1).mp l)

theorem transfer {W : Type} {sys : Scheme W} {d e p : Claim W} (more : Entails d e) :
    Defended sys e p → Defended sys d p := by
  have change (q) (t : Raw sys e q) : ∃ u : Raw sys d q, u.uses = t.uses := by
    induction t with
    | given => exact ⟨.deduce .given more,rfl⟩
    | deduce _ f ih =>
      obtain ⟨u,h⟩ := ih
      exact ⟨.deduce u f,h⟩
    | both _ _ l r =>
      obtain ⟨u,h⟩ := l
      obtain ⟨v,k⟩ := r
      exact ⟨.both u v,by simp [Raw.uses,h,k]⟩
    | project i _ ih =>
      obtain ⟨u,h⟩ := ih
      exact ⟨.project i u,by simp [Raw.uses,h]⟩
  rintro ⟨pool,h,support⟩
  refine ⟨pool,h,?_⟩
  intro q hq
  obtain ⟨a,ha⟩ := support q hq
  obtain ⟨b,hb⟩ := change q a
  exact ⟨b,fun i hi => ha i (hb ▸ hi)⟩

abbrev Sensor := Bool → Bool → Prop
def added (n : Nat) (r : Sensor) : Claim (Lab Test) :=
  fun w => evidence n both w ∧ r w.process w.calibration

def supported (n : Nat) (s : Bool) (r : Sensor) :=
  Defended (arch n s aTest bTest) (added n r) (output n s forecast)

def compatible (n : Nat) (s : Bool) (r : Sensor) :=
  supported n s r ∧ ∃ w : Lab Test, added n r w ∧
    ∀ i : Link, (arch n s aTest bTest).license i w

theorem comparison (n : Nat) (s : Bool) (r : Sensor) :
    supported n s r ∧ (compatible n s r ↔ r s s) := by
  have old : supported n s r := transfer (fun _ h => h.1) (take_away n s).1
  refine ⟨old,?_,?_⟩
  · rintro ⟨_,w,h,ok⟩
    have a : w.process = s := ok forecast
    have b : w.calibration = s := ok process
    simpa [a,b] using h.2
  intro h
  exact ⟨old,⟨steady,(true,true),s,s⟩,⟨⟨(regular n).1,rfl,rfl⟩,h⟩,fun i => by cases i <;> rfl⟩

theorem strict_test (n : Nat) (s : Bool) (r : Sensor) (live : ∃ x y, r x y) :
    Ground (arch n s aTest bTest) (added n r) (output n s forecast) ↔
      (∀ x y, r x y → x = s) ∨ (∀ x y, r x y → y = s) := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro no
    have fixed : ∀ q, Ground (arch n s aTest bTest) (added n r) q ↔ Entails (added n r) q := by
      apply no_amplification_iff.mpr
      intro i _ license
      exfalso
      apply no
      have z (x y) (h : r x y) := license ⟨steady,(true,true),x,y⟩ ⟨⟨(regular n).1,rfl,rfl⟩,h⟩
      change Link at i
      cases i
      · exact Or.inl z
      · exact Or.inr z
      exact Or.inl z
    obtain ⟨x,y,h⟩ := live
    have z : exampleStream n (!s) (n+2) = s :=
      (fixed _).mp g ⟨_,(true,true),x,y⟩ ⟨⟨(history n (!s)).1,rfl,rfl⟩,h⟩
    rw [(history ..).2] at z
    cases s <;> cases z
  intro yes
  apply Ground.project (s := arch n s aTest bTest) forecast
  · exact Ground.of_entails (fun _ h => h.1.1)
  rcases yes with a|b
  · exact Ground.of_entails (fun _ h => a _ _ h.2)
  exact Ground.project (s := arch n s aTest bTest) process
    (Ground.of_entails (fun _ h => h.1.2.1)) (Ground.of_entails (fun _ h => b _ _ h.2))

def reveal : Sensor := fun x _ => x = true
def either : Sensor := fun x y => x = true ∨ y = true
def flat : Sensor := fun _ _ => True

theorem separate (n : Nat) :
    compatible n true flat ∧ compatible n false flat ∧
    compatible n true reveal ∧ ¬ compatible n false reveal ∧
    Ground (arch n true aTest bTest) (added n reveal) (output n true forecast) ∧
    compatible n true either ∧ ¬ compatible n false either ∧
    supported n false either ∧
    ¬ Ground (arch n true aTest bTest) (added n either) (output n true forecast) := by
  refine ⟨(comparison ..).2.mpr trivial,(comparison ..).2.mpr trivial,
    (comparison ..).2.mpr rfl,fun h => Bool.false_ne_true ((comparison n false reveal).2.mp h),
    (strict_test _ _ _ ⟨true,false,rfl⟩).mpr (Or.inl (fun _ _ e => e)),
    (comparison ..).2.mpr (Or.inl rfl),?_,(comparison ..).1,?_⟩
  · intro h
    rcases (comparison ..).2.mp h with h|h <;> cases h
  intro g
  rcases (strict_test _ _ _ ⟨true,true,Or.inl rfl⟩).mp g with x|y
  · exact Bool.noConfusion (x false true (Or.inr rfl))
  exact Bool.noConfusion (y true false (Or.inl rfl))

theorem separate_worlds (n : Nat) (s : Bool) (r : Sensor) (h : r s s) :
    ∃ w : Lab Test, added n r w ∧ w.obs = (true,true) ∧
      (∀ i : Link, (arch n s aTest bTest).license i w ∧ output n s i w) ∧
      ¬ allLater w := by
  have model : ∃ u, E n u ∧ u (n+2) = s ∧ ¬ UP u := by
    cases s
    · exact ⟨changeAt n,(change n).1,(history n false).2,(change n).2.2.2⟩
    exact forecast_weaker n
  obtain ⟨u,e,f,no⟩ := model
  refine ⟨⟨u,(true,true),s,s⟩,⟨⟨e,rfl,rfl⟩,h⟩,rfl,?_,no⟩
  intro i
  cases i
  · exact ⟨rfl,f⟩
  · exact ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem back_to_bread (n : Nat) (r : Sensor) (h : r true true) :
    ¬ Defended (arch n true aTest bTest) (added n r) allLater ∧
    ¬ CommonLicense (arch n true aTest bTest) (added n r) allLater ∧
    ∃ w : Lab Test, added n r w ∧
      (∀ i : Link, (arch n true aTest bTest).license i w) ∧
      ¬ Forecast n w.loaves := by
  obtain ⟨v,hv,_,full,no⟩ := separate_worlds n true r h
  let w : Lab Test := ⟨changeAt n,(true,true),true,true⟩
  have hw : added n r w := ⟨⟨(change n).1,rfl,rfl⟩,h⟩
  refine ⟨?_,?_,w,hw,fun i => by cases i <;> rfl,(change n).2.2.1⟩
  · rintro ⟨pool,yes,defend⟩
    obtain ⟨t,_⟩ := defend _ yes
    exact no (check_use t v hv (fun i _ _ => (full i).2))
  intro c
  exact no (c forecast (fun _ e => e.1.1) (fun ent => (change n).2.2.1 (ent w hw))
    v ⟨hv,(full forecast).1⟩)

end Exchange

end Philosophy.Arguments.Induction
end
