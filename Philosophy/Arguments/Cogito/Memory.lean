module

public import Philosophy.Arguments.Cogito.Reasoning

@[expose] public section
namespace Philosophy.Arguments.Cogito

/- A true report supplies a reflective token and its bearer's label.
   It does not designate a persisting individual by definition. -/
namespace Memory
open Cartesian Reasoning
variable {s : Sorts} {N : Type}
abbrev Names (s : Sorts) (N : Type) := s.Time → s.Candidate → N

def report (name : Names s N) (thenAt : s.Time) (e : s.Token) (b : Case s) : Prop :=
  ∃ x, Mine b.scene Reflective {b.point with time := thenAt, token := e, center := x} ∧
    name thenAt x = name b.point.time b.point.center

def separates (name : Names s N) (thenAt now : s.Time) : Prop :=
  ∀ x y, name thenAt x = name now y → x = y

/-- Apply the identification rule to the actual bearer rather than
    strengthening truth of the report to first-person truth. -/
theorem recover {name : Names s N} {thenAt : s.Time} {e : s.Token} {b : Case s}
    (distinguish : separates name thenAt b.point.time)
    (truth : report name thenAt e b) : earlierOwn thenAt e b := by
  obtain ⟨x, mine, same⟩ := truth
  have who : x = b.point.center := distinguish _ _ same
  subst x
  exact mine

/-- Transport the result through the actual update semantics.
    Only performance safety, not the major for every mental act, is needed. -/
theorem update_both {name : Names s N} {thenAt : s.Time} {e : s.Token}
    {i : Info s} {a : Case s} (prior : i a) (live : own a)
    (truth : report name thenAt e a)
    (safe : ∀ b, i b → performsSafely b)
    (distinguish : ∀ b, i b → separates name thenAt b.point.time) :
    Fixes (learn (learn i own) (report name thenAt e)) a
      (fun b => present b ∧ earlierOwn thenAt e b ∧ existsAt thenAt b) := by
  refine ⟨⟨⟨prior,live⟩,truth⟩,?_⟩
  rintro b ⟨⟨ib,act⟩,r⟩
  have earlier := recover (distinguish b ib) r
  exact ⟨(direct prior live safe).2 b ⟨ib,act⟩,earlier,genuine_past _ _ _ (safe b ib) earlier⟩

def singleAgent (b : Case s) : Prop :=
  ∀ w t e, ∃ x, b.scene.agent w t e x ∧ ∀ y, b.scene.agent w t e y → y = x

/-- A fixed prior can exclude collisions. Test only bearers of the actual
    reported token in surviving cases, with no global restriction on labels. -/
theorem prior_iff {name : Names s N} {thenAt : s.Time} {e : s.Token}
    {i : Info s} {a : Case s} (ia : i a) (act : own a)
    (truth : report name thenAt e a) (sole : ∀ b, i b → singleAgent b) :
    Fixes (learn (learn i own) (report name thenAt e)) a (earlierOwn thenAt e) ↔
    ∀ b, i b → own b → ∀ x,
      Mine b.scene Reflective {b.point with time := thenAt, token := e, center := x} →
      name thenAt x = name b.point.time b.point.center → x = b.point.center := by
  constructor
  · intro fix b ib live x mine same
    have previous := fix.2 b ⟨⟨ib,live⟩,x,mine,same⟩
    obtain ⟨z,_,only⟩ := sole b ib b.point.world thenAt e
    exact (only x mine.2).trans (only b.point.center previous.2).symm
  · intro noRival
    refine ⟨⟨⟨ia,act⟩,truth⟩,?_⟩
    rintro b ⟨⟨ib,live⟩,x,mine,same⟩
    have eq := noRival b ib live x mine same
    subst x
    exact mine

section histories
variable [DecidableEq s.Time]

/-- A family of lawful scenes. All tokens at one date have the same sole
    performer. At every other date the center is the sole performer. -/
def history (w : s.World) (thenAt now : s.Time) (e : s.Token)
    (before current : s.Candidate) : Case s :=
  let m : Scene s :=
    { mode := fun _ _ _ => .conceive
      agent := fun _ t _ x => x = if t = thenAt then before else current
      bodily := fun _ _ _ => False }
  ⟨m,Thinks m,⟨w,now,e,current⟩⟩

theorem lawful (w : s.World) {thenAt now : s.Time} (later : now ≠ thenAt)
    (e : s.Token) (x y : s.Candidate) :
    let b := history (s:=s) w thenAt now e x y
    major b ∧ mindAlwaysThinks b ∧ singleAgent b ∧ own b ∧ present b ∧
      (existsAt thenAt b ↔ x = y) := by
  have act : own (history (s:=s) w thenAt now e x y) :=
    ⟨Or.inl rfl,(ite_eq_right later).symm⟩
  have law : major (history (s:=s) w thenAt now e x y) := fun _ _ _ h => h
  refine ⟨law,fun _ h => h,?_,act,law _ _ _ (own_thinks act),?_⟩
  · intro _ t _
    exact ⟨if t = thenAt then x else y,rfl,fun _ h => h⟩
  · constructor
    · rintro ⟨_,_,h⟩
      exact (h.trans (ite_eq_left rfl)).symm
    · intro h
      exact ⟨e,Or.inl (Or.inl rfl),h.symm.trans (ite_eq_left rfl).symm⟩

theorem reported (name : Names s N) (w : s.World) {thenAt now : s.Time}
    (e : s.Token) {x y : s.Candidate} (same : name thenAt x = name now y) :
    report name thenAt e (history w thenAt now e x y) :=
  ⟨x,⟨Or.inl rfl,(ite_eq_left rfl).symm⟩,same⟩

/-- Necessity ranges over all lawful alternatives, including those in
    which the only earlier thinker was the bearer of the reported name. -/
theorem guarantee_iff (name : Names s N) (w : s.World) {thenAt now : s.Time}
    (later : now ≠ thenAt) (e : s.Token) :
    (∀ b : Case s, b.point.time = now → major b → mindAlwaysThinks b →
      singleAgent b → own b → report name thenAt e b → existsAt thenAt b) ↔
    separates name thenAt now := by
  constructor
  · intro all x y same
    obtain ⟨law,mind,sole,act,_,criterion⟩ := lawful (s:=s) w later e x y
    exact criterion.mp (all (history w thenAt now e x y) rfl law mind sole act
      (reported name w e same))
  · intro sep b time law _ _ _ truth
    have d : separates name thenAt b.point.time := time.symm ▸ sep
    exact genuine_past _ _ _ (inference_supports_performance law) (recover d truth)
end histories

/- The first component is a shared public name. The second distinguishes
   two candidates with that name. Both possible first components occur. -/
abbrev People : Sorts := ⟨Unit,Bool,Unit,Bool × Bool⟩
def publicName : Names People Bool := fun _ x => x.1
def fullName : Names People (Bool × Bool) := fun _ x => x
def episode (other : Bool) : Case People :=
  history () false true () (false,other) (false,false)

def alternatives : Info People := fun b => b = episode false ∨ b = episode true

theorem paired (other : Bool) :
    let b := episode other
    major b ∧ mindAlwaysThinks b ∧ singleAgent b ∧ own b ∧ present b ∧
    report publicName false () b ∧
    (existsAt false b ↔ other = false) ∧ (earlierOwn false () b ↔ other = false) := by
  obtain ⟨law,mind,sole,act,now,criterion⟩ :=
    lawful (s:=People) () (by decide : true ≠ false) () (false,other) (false,false)
  have fact : report publicName false () (episode other) :=
    reported publicName () () (x:=(false,other)) (y:=(false,false)) rfl
      (thenAt:=false) (now:=true)
  have past : existsAt false (episode other) ↔ other = false :=
    criterion.trans ⟨fun h => congrArg Prod.snd h,fun h => congrArg (Prod.mk false) h⟩
  refine ⟨law,mind,sole,act,now,fact,past,?_,?_⟩
  · exact fun h => past.mp (genuine_past _ _ _ (inference_supports_performance law) h)
  · rintro rfl
    exact ⟨Or.inl rfl,rfl⟩

/-- The direct trace is available in the ledger even without
    an explicit entry. Its tacit background still includes the major. -/
theorem uncited :
    Allowed alternatives alternatives (episode false) false .attend ∧
    ¬ Allowed alternatives alternatives (episode false) false .applyMajor ∧
    Fixes (learn alternatives own) (episode false) present := by
  have law : Fixes alternatives (episode false) major := by
    refine ⟨Or.inl rfl,?_⟩
    intro b hb
    rcases hb with rfl|rfl
    · exact (paired false).1
    · exact (paired true).1
  have directTrace : Allowed alternatives alternatives (episode false) false .attend :=
    ⟨law,(paired false).2.2.2.1,id,
      fun _ h => h,fun b hb => inference_supports_performance (law.2 b hb)⟩
  exact ⟨directTrace,fun h => Bool.noConfusion (h.2.2.1 rfl),route_sound directTrace⟩

/-- Every further test determined by the full current observation
    retains the namesake if it retains the actual case. Both alternatives
    satisfy the true report, including its specified date and token. -/
theorem namesake_limit (test : Info People) (locality : Local test)
    (hit : test (episode false)) :
    let i := learn (learn (learn alternatives own) (report publicName false ())) test
    Visible (episode false) = Visible (episode true) ∧
    earlierOwn false () (episode false) ∧
    Fixes i (episode false) present ∧
    ¬ Fixes i (episode false) (existsAt false) ∧
    ¬ Fixes i (episode false) (earlierOwn false ()) := by
  have vis : Visible (episode false) = Visible (episode true) := rfl
  obtain ⟨_,_,_,a,_,r,_,ea⟩ := paired false
  obtain ⟨_,_,_,b,_,s',past,eb⟩ := paired true
  let i := learn (learn (learn alternatives own) (report publicName false ())) test
  have good : i (episode false) := ⟨⟨⟨Or.inl rfl,a⟩,r⟩,hit⟩
  have bad : i (episode true) := ⟨⟨⟨Or.inr rfl,b⟩,s'⟩,locality _ _ vis hit⟩
  refine ⟨vis,ea.mpr rfl,⟨good,?_⟩,?_,?_⟩
  · intro c h
    rcases h.1.1.1 with rfl|rfl
    · exact (paired false).2.2.2.2.1
    · exact (paired true).2.2.2.2.1
  · exact fun h => Bool.noConfusion (past.mp (h.2 _ bad))
  · exact fun h => Bool.noConfusion (eb.mp (h.2 _ bad))

/-- A nonempty repair. Only the augmented old report tests the second
    coordinate. No present-token observation has acquired that power. -/
theorem repair :
    Fixes (learn (learn alternatives own) (report fullName false ())) (episode false)
      (fun b => present b ∧ earlierOwn false () b ∧ existsAt false b) := by
  refine update_both (Or.inl rfl) (paired false).2.2.2.1 ?_ ?_ ?_
  · exact ⟨(false,false),⟨Or.inl rfl,rfl⟩,rfl⟩
  · intro b h
    rcases h with rfl|rfl
    · exact inference_supports_performance (paired false).1
    · exact inference_supports_performance (paired true).1
  · exact fun _ _ _ _ h => h

/-- Even identifiers unique at each date can be reassigned. -/
def reissued : Names People (Bool × Bool) :=
  fun t x => (x.1, if t then x.2 else !x.2)

theorem reissue :
    (∀ t x y, reissued t x = reissued t y → x = y) ∧
    report reissued false () (episode true) ∧ ¬ existsAt false (episode true) := by
  refine ⟨?_,⟨(false,true),⟨Or.inl rfl,rfl⟩,rfl⟩,
    fun h => Bool.noConfusion ((paired true).2.2.2.2.2.2.1.mp h)⟩
  rintro t ⟨a,b⟩ ⟨c,d⟩ h
  have eq : a = c := congrArg Prod.fst h
  subst c
  cases t <;> cases b <;> cases d <;> first
    | rfl
    | exact Bool.noConfusion (congrArg Prod.snd h)

end Memory

end Philosophy.Arguments.Cogito
