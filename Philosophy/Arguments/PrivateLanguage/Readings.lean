module

public import Philosophy.Arguments.PrivateLanguage.Reconstruction

/-!
# Wittgenstein — Private language

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.PrivateLanguage

/-!
## Alternative premises

Can successful pressure reports rule out systematic misidentification?
-/

namespace Alternatives
open Reconstruction
variable {D : Type}

theorem control {h : Diary D Bool} {first day : D}
    (link : Accompanies Eq first h) (a : Alarm day h.book) :
    ¬ Right Eq first day h ∧ ¬ PressureRight day h.book :=
  ⟨alarm_sound link day a, fun ok => a.2 (ok.mp a.1)⟩

theorem recurrence_freedom (r : Record D) (first : D) (q : D → Bool) :
    (∃ h : Diary D Bool, h.book = r ∧ Accompanies Eq first h ∧
      ∀ d, Recurs Eq first d h ↔ q d = true) ↔
    q first = true ∧ ∀ d, q d = true → r.rise d = true := by
  constructor
  · rintro ⟨h, rfl, link, agree⟩
    exact ⟨(agree first).mp rfl, fun d hq => link d ((agree d).mpr hq)⟩
  · rintro ⟨base, link⟩
    refine ⟨⟨r, q⟩, rfl, ?_, ?_⟩
    · intro d h
      exact link d (Eq.trans (Eq.symm h) base)
    · intro d
      change q first = q d ↔ q d = true
      rw [base]
      exact eq_comm

theorem systematic [DecidableEq D] (r : Record D) (first : D)
    (s : Sincere r first) (ok : ∀ d, PressureRight d r) :
    ∃ h k : Diary D Bool, h.book = r ∧ k.book = r ∧
      Accompanies Eq first h ∧ Accompanies Eq first k ∧
      (∀ d, Right Eq first d h) ∧
      ∀ d, d ≠ first → r.mark d = true → ¬ Right Eq first d k := by
  obtain ⟨h, hr, hl, ha⟩ := (recurrence_freedom r first r.mark).mpr
    ⟨s.1, fun d => (ok d).mp⟩
  obtain ⟨k, kr, kl, ka⟩ := (recurrence_freedom r first (fun d => decide (d = first))).mpr
    ⟨by simp, fun d eq => by
      have := of_decide_eq_true eq
      subst d
      exact (ok first).mp s.1⟩
  refine ⟨h, k, hr, kr, hl, kl, ?_, ?_⟩
  · intro d
    unfold Right
    rw [hr]
    exact (ha d).symm
  · intro d later marked right
    exact later (of_decide_eq_true ((ka d).mp (right.mp (kr.symm ▸ marked))))

def omission : Diary Bool Bool :=
  ⟨⟨fun d => !d, fun d => !d, fun _ => true⟩, id⟩

theorem missing :
    Sincere omission.book false ∧ Accompanies Eq false omission ∧
    Right Eq false true omission ∧ ¬ PressureRight true omission.book ∧
    (omission.book.mark true = true → omission.book.rise true = true) :=
  ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, Iff.rfl,
    fun h => Bool.false_ne_true (h.mpr rfl), fun _ => rfl⟩

end Alternatives

/-!
## Boundary case

Can a diarist be sure of a mistake without knowing which entry was wrong?
-/

namespace Boundary
open Reconstruction

variable {E D O : Type}

def allRight (r : E → E → Prop) (a : D) (h : Diary D E) :=
  ∀ d, Right r a d h

-- Even if a reviewer only needs to discredit the diary in aggregate.
theorem whole (r : E → E → Prop) (law : Equivalence r)
    (x y : E) (diff : ¬r x y) (a : D)
    (permit : Record D → Prop) (start : ∀ b, permit b → b.mark a = true)
    (review : Record D → O) :
    ¬ CanFlag (fun h => permit h.book) (allRight r a) (fun h => review h.book) := by
  intro flag
  obtain ⟨h, ok, force⟩ := (flag_iff _ _ _).mp flag
  let k : Diary D E := ⟨h.book,fun d => if h.book.mark d then x else y⟩
  apply force k ok rfl
  intro d
  simp only [Right,Recurs,k,start h.book ok,ite_true]
  cases h.book.mark d <;> simp [diff,law.refl]

theorem conflict (r : E → E → Prop) (law : Equivalence r) (a i j : D)
    (h : Diary D E) (pair : r (h.episode i) (h.episode j))
    (yes : h.book.mark i = true) (no : h.book.mark j = false) :
    ¬(Right r a i h ∧ Right r a j h) := by
  intro both
  exact Bool.false_ne_true (no.symm.trans
    (both.2.mpr (law.trans (both.1.mp yes) pair)))

abbrev Day := Fin 3
def entry (d : Day) := decide (d ≠ 2)
def book : Record Day := ⟨entry,entry,fun _ => true⟩
def sample (v : Bool) : Diary Day Bool :=
  ⟨book,fun d => if d = 0 then false else v⟩
def laterPair (h : Diary Day Bool) :=
  h.book = book ∧ h.episode 1 = h.episode 2 ∧ Accompanies Eq 0 h
def ok (d : Day) := Right (E := Bool) Eq 0 d

theorem admissible (v : Bool) :
    laterPair (sample v) ∧ Sincere (sample v).book 0 ∧
    (ok 1 (sample v) ↔ v = false) ∧ (ok 2 (sample v) ↔ v = true) := by
  refine ⟨⟨rfl,rfl,fun _ _ => rfl⟩,⟨rfl,fun _ => rfl⟩,?_⟩
  cases v <;> simp [ok,Right,Recurs,sample,book,entry]

theorem unsited :
    CanFlag laterPair (fun h => ok 1 h ∧ ok 2 h) Diary.book ∧
    ¬ CanFlag laterPair (ok 1) Diary.book ∧
    ¬ CanFlag laterPair (ok 2) Diary.book := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun _ => True,⟨sample true,(admissible true).1,True.intro⟩,?_⟩
    intro h p _
    exact conflict Eq ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ 0 1 2 h p.2.1
      (by rw [p.1]; rfl) (by rw [p.1]; rfl)
  · intro f
    obtain ⟨h,p,z⟩ := (flag_iff _ _ _).mp f
    exact z (sample false) (admissible false).1 p.1.symm
      ((admissible false).2.2.1.mpr rfl)
  · intro f
    obtain ⟨h,p,z⟩ := (flag_iff _ _ _).mp f
    exact z (sample true) (admissible true).1 p.1.symm
      ((admissible true).2.2.2.mpr rfl)

def accurate : Record Day := ⟨entry,entry,entry⟩
def revised (v : Bool) : Diary Day Bool := {sample v with book := accurate}
def check (h : Diary Day Bool) := h.book = accurate ∧ h.episode 1 = h.episode 2
def linked (h : Diary Day Bool) := check h ∧ Accompanies Eq 0 h

theorem pressure_use (v : Bool) :
    check (revised v) ∧ Sincere (revised v).book 0 ∧
    (∀ d, PressureRight d (revised v).book) ∧
    (ok 1 (revised v) ↔ v = false) ∧ (ok 2 (revised v) ↔ v = true) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,fun _ => rfl⟩,fun _ => Iff.rfl,(admissible v).2.2⟩

theorem unlocated :
    CanFlag check (fun h => ok 1 h ∧ ok 2 h) Diary.book ∧
    ¬ CanFlag check (ok 1) Diary.book ∧ ¬ CanFlag check (ok 2) Diary.book := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun b => b.mark 1 = true ∧ b.mark 2 = false,
      ⟨revised true,(pressure_use true).1,rfl,rfl⟩,?_⟩
    intro h p signs
    exact conflict Eq ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ 0 1 2 h p.2 signs.1 signs.2
  · intro f
    obtain ⟨h,p,z⟩ := (flag_iff _ _ _).mp f
    exact z (revised false) (pressure_use false).1 p.1.symm
      ((pressure_use false).2.2.2.1.mpr rfl)
  · intro f
    obtain ⟨h,p,z⟩ := (flag_iff _ _ _).mp f
    exact z (revised true) (pressure_use true).1 p.1.symm
      ((pressure_use true).2.2.2.2.mpr rfl)

theorem restore : linked (revised true) ∧
    (∀ h, linked h → ¬ok 1 h ∧ ok 2 h) ∧
    CanFlag linked (ok 1) Diary.book := by
  have witness : linked (revised true) := by
    refine ⟨(pressure_use true).1,?_⟩
    intro d
    match d with
    | 0 => exact fun _ => rfl
    | 1 => exact fun _ => rfl
    | 2 => exact fun h => False.elim (Bool.false_ne_true h)
  have all (h) (p : linked h) : ¬ok 1 h ∧ ok 2 h := by
    have absent : ¬Recurs Eq 0 2 h := by
      intro recurrence
      have rise := p.2 2 recurrence
      rw [p.1.1] at rise
      exact Bool.false_ne_true rise
    constructor
    · intro yes
      exact absent ((yes.mp (by rw [p.1.1]; rfl)).trans p.1.2)
    · constructor
      · intro m
        rw [p.1.1] at m
        exact False.elim (Bool.false_ne_true m)
      · exact fun r => False.elim (absent r)
  exact ⟨witness,all,fun b => b.rise 2 = false,⟨revised true,witness,rfl⟩,
    fun h p _ => (all h p).1⟩

def clean : Diary Day Bool := ⟨accurate,fun d => !entry d⟩

theorem remove_pair :
    clean.book = (revised true).book ∧ Accompanies Eq 0 clean ∧
    allRight Eq 0 clean ∧ ¬check clean ∧
    ¬CanFlag (fun h => h.book = accurate ∧ Accompanies Eq 0 h)
      (fun h => ok 1 h ∧ ok 2 h) Diary.book := by
  have okEvery : allRight Eq 0 clean := by
    intro d
    simp [Right,Recurs,clean,accurate,entry]
  have link : Accompanies Eq 0 clean := fun d h => (okEvery d).mpr h
  refine ⟨rfl,link,okEvery,fun j => Bool.false_ne_true j.2,?_⟩
  intro f
  obtain ⟨h,p,z⟩ := (flag_iff _ _ _).mp f
  exact z clean ⟨rfl,link⟩ p.1.symm ⟨okEvery 1,okEvery 2⟩

def positiveOnly (d : Day) (h : Diary Day Bool) :=
  h.book.mark d = true → Recurs Eq 0 d h

theorem silence :
    (∀ d, positiveOnly d (revised false)) ∧ ¬ok 2 (revised false) ∧
    ¬CanFlag check (fun h => positiveOnly 1 h ∧ positiveOnly 2 h) Diary.book ∧
    CanFlag linked (positiveOnly 1) Diary.book := by
  have honest (d) : positiveOnly d (revised false) := by
    intro _
    simp [Recurs,revised,sample]
  refine ⟨honest,fun z => Bool.false_ne_true ((pressure_use false).2.2.2.2.mp z),?_,?_⟩
  · intro f
    obtain ⟨h,p,z⟩ := (flag_iff _ _ _).mp f
    exact z (revised false) (pressure_use false).1 p.1.symm ⟨honest 1,honest 2⟩
  · refine ⟨fun b => b.rise 2 = false,⟨revised true,restore.1,rfl⟩,?_⟩
    intro h okh _ sound
    exact (restore.2.1 h okh).1 ⟨sound,fun _ => by rw [okh.1.1]; rfl⟩

-- On a broader class the test can abstain when both entries agree.
def paired (h : Diary Day Bool) := Sincere h.book 0 ∧ h.episode 1 = h.episode 2
def alert (b : Record Day) := b.mark 1 = true ∧ b.mark 2 = false

theorem selective :
    (∀ h, paired h → alert h.book → ¬(ok 1 h ∧ ok 2 h)) ∧
    (∃ h, paired h ∧ alert h.book) ∧
    (∃ h, paired h ∧ ¬alert h.book ∧ allRight Eq 0 h) := by
  refine ⟨fun h p signs => conflict Eq ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ 0 1 2 h p.2 signs.1 signs.2,
    ⟨revised true,⟨(pressure_use true).2.1,rfl⟩,rfl,rfl⟩,?_⟩
  exact ⟨⟨⟨fun _ => true,fun _ => true,fun _ => true⟩,fun _ => false⟩,⟨⟨rfl,fun _ => rfl⟩,rfl⟩,
    fun h => Bool.false_ne_true h.2.symm,fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩

def broad (h : Diary Day Bool) := paired h ∧ ∀ d, h.book.rise d = true
def fill (b : Record Day) (i : Day) : Diary Day Bool :=
  ⟨b,fun d => if d = 0 then true else b.mark i⟩

theorem scope (b : Record Day) (s : Sincere b 0) (up : ∀ d, b.rise d = true) :
    (∃ h, broad h ∧ h.book = b ∧ allRight Eq 0 h) ↔ b.mark 1 = b.mark 2 := by
  constructor
  · rintro ⟨h,⟨⟨_,e⟩,_⟩,rfl,okh⟩
    have one := okh 1
    have two := okh 2
    unfold Right Recurs at one two
    rw [e] at one
    cases a : h.book.mark 1 <;> cases c : h.book.mark 2 <;> grind
  · intro h
    refine ⟨fill b 1,⟨⟨s,rfl⟩,up⟩,rfl,?_⟩
    intro d
    match d with
    | 0 => exact ⟨fun _ => rfl,fun _ => s.1⟩
    | 1 => exact ⟨Eq.symm,Eq.symm⟩
    | 2 => exact ⟨fun z => (h.trans z).symm,fun z => h.symm.trans z.symm⟩

theorem neither_date (d : Day) (later : d ≠ 0) :
    ¬CanFlag broad (ok d) Diary.book := by
  intro alarm
  obtain ⟨h,⟨⟨s,_⟩,up⟩,z⟩ := (flag_iff _ _ _).mp alarm
  apply z (fill h.book d) ⟨⟨s,rfl⟩,up⟩ rfl
  simp [ok,Right,Recurs,fill,later]

end Boundary

/-!
## Related arguments

Can one fallible recognizer check a private diary against an independent sample?
-/

namespace Exchange
open Reconstruction

variable {E L : Type}

def marked (h : Diary Bool E) := Sincere h.book false ∧ h.book.mark true = true

def sample (x y : E) : Diary Bool E :=
  ⟨⟨fun _ => true,fun _ => true,fun _ => true⟩,fun t => if t then y else x⟩

theorem copied (r : E → E → Prop) (law : Equivalence r)
    (diff : ∀ e, ∃ x, ¬ r e x) (read : Record Bool → L) :
    ¬ CanFlag (fun h => marked h) (Right r false true)
      (fun h => (read h.book,read h.book)) :=
  no_correction r law diff false true Bool.noConfusion
    (fun b => Sincere b false ∧ b.mark true = true) (fun b => (read b,read b))

/- A comparison uses the episode on each date. The meanings of the two
readings may differ. Its target is the original positive mark. -/
def report (a b : E → L) (h : Diary Bool E) :=
  (a (h.episode false),b (h.episode true))

def safe (r : E → E → Prop) (a b : E → L) :=
  ∀ h, marked h → (report a b h).1 ≠ (report a b h).2 → ¬ Right r false true h

theorem criterion (r : E → E → Prop) (law : Equivalence r) (a b : E → L) :
    safe r a b ↔ (∀ x, a x = b x) ∧ (∀ x y, r x y → a x = a y) := by
  have transfer (h : safe r a b) (x y : E) (xy : r x y) : a x = b y := by
    apply Classical.byContradiction
    intro miss
    exact h (sample x y) ⟨⟨rfl,fun _ => rfl⟩,rfl⟩ miss
      ⟨fun _ => xy,fun _ => rfl⟩
  constructor
  · intro h
    exact ⟨fun x => transfer h x x (law.refl x),
      fun x y e => (transfer h x y e).trans (transfer h y y (law.refl y)).symm⟩
  · rintro ⟨agree,respect⟩ h m disagree ok
    exact disagree ((respect _ _ (ok.mp m.2)).trans (agree _))

theorem usable (r : E → E → Prop) (a : E → L) (s : safe r a a)
    (x y : E) (distinct : a x ≠ a y) :
    CanFlag marked (Right r false true) (report a a) ∧
    marked (sample x x) ∧
    (report a a (sample x x)).1 = (report a a (sample x x)).2 := by
  exact ⟨⟨fun q => q.1 ≠ q.2,⟨sample x y,⟨⟨rfl,fun _ => rfl⟩,rfl⟩,distinct⟩,s⟩,
    ⟨⟨rfl,fun _ => rfl⟩,rfl⟩,rfl⟩

/- A single noninjective reading can refute a disputed repeat while
being unable to certify another. -/
abbrev Episode := Option Bool
def coarse := @Option.isSome Bool
theorem law : Equivalence (@Eq Episode) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

theorem lossy :
    CanFlag marked (Right (@Eq Episode) false true) (report coarse coarse) ∧
    report coarse coarse (sample (some true) (some false)) =
      report coarse coarse (sample (some true) (some true)) ∧
    ¬ Right Eq false true (sample (some true) (some false)) ∧
    Right Eq false true (sample (some true) (some true)) := by
  have s : safe Eq coarse coarse :=
    (criterion _ law _ _).mpr ⟨fun _ => rfl,fun _ _ e => congrArg coarse e⟩
  exact ⟨(usable _ _ s none (some false) (fun h => Bool.noConfusion h)).1,
    rfl,fun h => Bool.noConfusion (Option.some.inj (h.mp rfl)),⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem names :
    safe Eq Bool.not Bool.not ∧ ¬ safe Eq id Bool.not ∧
    ¬ Right Eq false true (sample false true) ∧
    (report id Bool.not (sample false true)).1 =
      (report id Bool.not (sample false true)).2 := by
  have l : Equivalence (@Eq Bool) := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  exact ⟨(criterion _ l _ _).mpr ⟨fun _ => rfl,fun _ _ h => congrArg _ h⟩,
    fun h => Bool.noConfusion (((criterion _ l id Bool.not).mp h).1 false),
    fun h => Bool.noConfusion (h.mp rfl),rfl⟩

/- The same episodes are available for direct inspection throughout.
Only the permitted grouping changes. Each proposed rule isolates a
single kind, leaving the other two together. -/
def grouping (k : Episode) := splitBy (· = k)
def identifies (allow : Episode → Prop) (x y : Episode) :=
  ∀ k, allow k → ¬ grouping k x y

theorem nontrivial (k : Episode) :
    Equivalence (grouping k) ∧ ∃ x, ¬ grouping k k x := by
  refine ⟨partition_law _,?_⟩
  cases k with
  | none => exact ⟨some true,fun h => by cases h.mp rfl⟩
  | some b => exact ⟨none,fun h => by cases h.mp rfl⟩

theorem open_rule (x y : Episode) : ¬ identifies (fun _ => True) x y := by
  have other : ∃ k : Episode, x ≠ k ∧ y ≠ k := by
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;>
      first | exact ⟨none,by decide,by decide⟩ |
        exact ⟨some true,by decide,by decide⟩ |
        exact ⟨some false,by decide,by decide⟩
  obtain ⟨k,a,b⟩ := other
  exact fun h => h k True.intro ⟨fun e => (a e).elim,fun e => (b e).elim⟩

def trained (k : Episode) := ¬ grouping k none (some false)

theorem training :
    trained none ∧ trained (some false) ∧
    identifies trained none (some false) ∧
    ¬ identifies trained none (some true) ∧
    coarse none ≠ coarse (some true) ∧
    ¬ Right (grouping none) false true (sample none (some true)) ∧
    Right (grouping (some false)) false true (sample none (some true)) := by
  have n : trained none := fun h => by cases h.mp rfl
  have f : trained (some false) := fun h => by cases h.mpr rfl
  have matchY : grouping (some false) none (some true) :=
    ⟨(fun h => by cases h),fun h => by cases h⟩
  exact ⟨n,f,fun _ h => h,fun h => h _ f matchY,
    (fun h => Bool.noConfusion h),(fun h => by cases h.mp rfl |>.mp rfl),
    ⟨fun _ => matchY,fun _ => rfl⟩⟩

theorem calibration (k : Episode) :
    safe (grouping k) coarse coarse ↔ k = none := by
  rw [criterion _ (nontrivial k).1]
  constructor
  · intro h
    rcases k with _|b
    · rfl
    · have pair : grouping (some b) none (some (!b)) :=
        ⟨(fun h => by cases h),fun eq => by cases b <;> cases eq⟩
      exact Bool.noConfusion (h.2 _ _ pair)
  · rintro rfl
    refine ⟨fun _ => rfl,?_⟩
    rintro (_|a) (_|b) same
    · rfl
    · cases same.mp rfl
    · cases same.mpr rfl
    · rfl

theorem recheck :
    CanFlag marked (Right (grouping none) false true) (report coarse coarse) ∧
    ¬ safe (grouping (some false)) coarse coarse ∧
    ¬ FixedBy (none : Episode) (· = some false) (some true) := by
  refine ⟨(usable _ coarse ((calibration none).mpr rfl)
    none (some true) training.2.2.2.2.1).1, (fun h => by cases (calibration _).mp h),?_⟩
  rw [fixation_iff]
  simp
end Exchange

end Philosophy.Arguments.PrivateLanguage
end
