module

public import Philosophy.Arguments.Cogito.JointReports

@[expose] public section
namespace Philosophy.Arguments.Cogito

/- The owner of each mental act can be unique even when two true reports
about different acts fail to concern one subject. The first test is about
information in reports. The second varies the surrounding acts. -/
namespace Recollection
open Cartesian Reasoning Memory
variable {s : Sorts} {U V : Type}

def bear (b : Case s) (t : s.Time) (e : s.Token) (x : s.Candidate) :=
  Mine b.scene Reflective {b.point with time := t, token := e, center := x}

def joined (p : Names s U) (q : Names s V) (b : Case s)
    (t : s.Time) (e f : s.Token) :=
  ∃ x, bear b t e x ∧ bear b t f x ∧
    p t x = p b.point.time b.point.center ∧ q t x = q b.point.time b.point.center

def coincident (b : Case s) (t : s.Time) (e f : s.Token) :=
  ∀ x y, bear b t e x → bear b t f y → x = y

theorem collect (p : Names s U) (q : Names s V) (b : Case s)
    (t : s.Time) (e f : s.Token) (link : coincident b t e f) :
    (report p t e b ∧ report q t f b) ↔ joined p q b t e f := by
  constructor
  · rintro ⟨⟨x,hx,h⟩,⟨y,hy,k⟩⟩
    have eq := link x y hx hy
    subst y
    exact ⟨x,hx,hy,h,k⟩
  · rintro ⟨x,hx,hy,h,k⟩
    exact ⟨⟨x,hx,h⟩,⟨x,hy,k⟩⟩

def mark (t : s.Time) (x : s.Candidate) : Names s Prop :=
  fun u y => u = t → y = x

theorem can_name {b : Case s} {t : s.Time} {e : s.Token} {x : s.Candidate}
    (later : b.point.time ≠ t) (hx : bear b t e x) :
    report (mark (s := s) t x) t e b :=
  ⟨x,hx,propext ⟨fun _ same => (later same).elim,fun _ _ => rfl⟩⟩

/-- A uniform test over all labels. These probes are a modeller's tools.
    The theorem does not ascribe all such probes to a meditator. -/
theorem exact_link (b : Case s) (t : s.Time) (e f : s.Token)
    (later : b.point.time ≠ t) :
    (∀ p q : Names s Prop, report p t e b → report q t f b → joined p q b t e f) ↔
      coincident b t e f := by
  constructor
  · intro test x y hx hy
    obtain ⟨z,_,_,a,c⟩ := test _ _ (can_name later hx) (can_name later hy)
    have zx : z = x := (Eq.mpr a (fun h => (later h).elim)) rfl
    have zy : z = y := (Eq.mpr c (fun h => (later h).elim)) rfl
    exact zx.symm.trans zy
  · intro h p q u v
    exact (collect p q b t e f h).mp ⟨u,v⟩

theorem actual_recovery {p : Names s U} {q : Names s V} {b : Case s}
    {t : s.Time} {e f : s.Token} (safe : performsSafely b)
    (distinct : separates (JointReports.joint p q) t b.point.time)
    (link : coincident b t e f) (left : report p t e b) (right : report q t f b) :
    earlierOwn t e b ∧ earlierOwn t f b ∧ existsAt t b := by
  obtain ⟨x,u,v,a,c⟩ := (collect p q b t e f link).mp ⟨left,right⟩
  have who := distinct x b.point.center (Prod.ext a c)
  subst x
  exact ⟨u,v,genuine_past _ _ _ safe u⟩

abbrev S : Sorts := ⟨Unit,Bool,Bool,Bool × Bool⟩
def first : Names S Bool := fun _ x => x.1
def second : Names S Bool := fun _ x => x.2
def actor (m t e : Bool) := if t || m then (false,false) else (e,!e)
def story (m : Bool) : Case S :=
  let sc : Scene S :=
    { mode := fun _ _ _ => .conceive
      agent := fun _ t e x => x = actor m t e
      bodily := fun _ _ _ => False }
  ⟨sc,Thinks sc,⟨(),true,false,(false,false)⟩⟩

def evidence (b : Case S) :=
  own b ∧ report first false false b ∧ report second false true b

theorem agreement (m : Bool) :
    let b := story m
    major b ∧ singleAgent b ∧ mindAlwaysThinks b ∧ present b ∧
    separates (JointReports.joint first second) false true ∧ evidence b := by
  refine ⟨fun _ _ _ h => h,fun _ t e => ⟨actor m t e,rfl,fun _ h => h⟩,
    fun _ h => h,⟨false,Or.inl (Or.inl rfl),rfl⟩,
    fun _ _ h => h,⟨Or.inl rfl,rfl⟩,?_,?_⟩
  · exact ⟨actor m false false,⟨Or.inl rfl,rfl⟩,by cases m <;> rfl⟩
  · exact ⟨actor m false true,⟨Or.inl rfl,rfl⟩,by cases m <;> rfl⟩

theorem different_past :
    Visible (story true) = Visible (story false) ∧
    coincident (story true) false false true ∧ ¬coincident (story false) false false true ∧
    existsAt false (story true) ∧ ¬existsAt false (story false) := by
  refine ⟨rfl,fun _ _ u v => Eq.trans u.2 (Eq.symm v.2),?_,
    ⟨false,Or.inl (Or.inl rfl),rfl⟩,?_⟩
  · intro co
    exact Bool.noConfusion (congrArg Prod.fst
      (co (false,true) (true,false) ⟨Or.inl rfl,rfl⟩ ⟨Or.inl rfl,rfl⟩))
  · rintro ⟨e,_,h⟩
    cases e
    · exact Bool.noConfusion (congrArg Prod.snd h)
    · exact Bool.noConfusion (congrArg Prod.fst h)

def admissible (b : Case S) := b = story true ∨ b = story false

theorem locality (test : Info S) (here : test (story true)) (localTest : Local test) :
    let after := learn (learn admissible evidence) test
    Fixes after (story true) present ∧ ¬ Fixes after (story true) (existsAt false) := by
  have ok : ∀ m, learn admissible evidence (story m) := fun m =>
    ⟨by cases m <;> simp [admissible], (agreement m).2.2.2.2.2⟩
  refine ⟨⟨⟨ok true,here⟩,?_⟩,fun past =>
    different_past.2.2.2.2 (past.2 _ ⟨ok false,localTest _ _ different_past.1 here⟩)⟩
  rintro _ ⟨⟨(rfl|rfl),_⟩,_⟩
  · exact (agreement true).2.2.2.1
  · exact (agreement false).2.2.2.1

theorem recover_past :
    Fixes (learn (learn admissible evidence) (fun b => coincident b false false true))
      (story true) (existsAt false) := by
  refine ⟨⟨⟨Or.inl rfl,(agreement true).2.2.2.2.2⟩,different_past.2.1⟩,?_⟩
  rintro _ ⟨⟨(rfl|rfl),_⟩,h⟩
  · exact different_past.2.2.2.1
  · exact (different_past.2.2.1 h).elim

end Recollection
namespace Recollection
open Cartesian Reasoning Memory
variable {s : Sorts}

/-- A selection of retained observations at a common index.
    Only those tokens, including their complete attribution data, are fixed. -/
def FromRecord (m : Scene s) (k : ClassOfActs) (p : Point s) (keep : s.Token → Prop) :=
  ∀ n, (∀ e, keep e → SameToken m n {p with token := e}) →
    ∀ d, Grounded n k d → Ego d p

theorem from_record_iff (m : Scene s) (k : ClassOfActs) (quiet : ¬k .idle)
    (p : Point s) (keep : s.Token → Prop) [DecidablePred keep] :
    FromRecord m k p keep ↔ ∃ e, keep e ∧ Mine m k {p with token := e} := by
  constructor
  · intro every
    let n : Scene s := { m with mode := fun w t e => if keep e then m.mode w t e else .idle }
    have agrees : ∀ e, keep e → SameToken m n {p with token := e} :=
      fun _ h => ⟨ite_eq_left h,fun _ => Iff.rfl⟩
    obtain ⟨e,v,u⟩ := every n agrees _ (least_is_grounded _ k)
    by_cases h : keep e
    · exact ⟨e,h,Eq.mp (congrArg k (agrees e h).1) v,u⟩
    · have idle : n.mode p.world p.time e = .idle := ite_eq_right h
      exact (quiet (Eq.mp (congrArg k idle) v)).elim
  · rintro ⟨e,h,u,v⟩ n agrees d g
    exact g _ _ _ _ (Eq.mpr (congrArg k (agrees e h).1) u) (((agrees e h).2 _).mpr v)

theorem pair [DecidableEq s.Token] (b : Case s) (t : s.Time) (e f : s.Token) :
    FromRecord b.scene Reflective {b.point with time := t} (fun k => k = e ∨ k = f) ↔
      earlierOwn t e b ∨ earlierOwn t f b := by
  rw [from_record_iff _ _ (by simp [Reflective])]
  constructor
  · rintro ⟨_,(rfl|rfl),h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨e,Or.inl rfl,h⟩
    · exact ⟨f,Or.inr rfl,h⟩

/- The same two reports can also determine existence while leaving it
open which token was the subject's. The two readings select different
tokens. Single ownership is retained. -/
def assigned (j t e : Bool) :=
  if t || (e == j) then (false,false) else (e,!e)
def shift (j : Bool) : Case S :=
  let sc : Scene S :=
    { mode := fun _ _ _ => .conceive
      agent := fun _ t e x => x = assigned j t e
      bodily := fun _ _ _ => False }
  ⟨sc,Thinks sc,⟨(),true,false,(false,false)⟩⟩

theorem either_token (j : Bool) :
    let b := shift j
    singleAgent b ∧ evidence b ∧ major b ∧ existsAt false b ∧
    earlierOwn false j b ∧ ¬earlierOwn false (!j) b ∧
    ¬coincident b false false true ∧ Visible b = Visible (story true) := by
  refine ⟨fun _ t e => ⟨assigned j t e,rfl,fun _ h => h⟩,
    ⟨⟨Or.inl rfl,rfl⟩,⟨assigned j false false,⟨Or.inl rfl,rfl⟩,by cases j <;> rfl⟩,
      ⟨assigned j false true,⟨Or.inl rfl,rfl⟩,by cases j <;> rfl⟩⟩,
    fun _ _ _ h => h,⟨j,Or.inl (Or.inl rfl),by cases j <;> rfl⟩,
    ⟨Or.inl rfl,by cases j <;> rfl⟩,?_,?_,rfl⟩
  · intro h
    cases j
    · exact Bool.noConfusion (congrArg Prod.fst h.2)
    · exact Bool.noConfusion (congrArg Prod.snd h.2)
  · intro co
    have bad := co (assigned j false false) (assigned j false true) ⟨Or.inl rfl,rfl⟩ ⟨Or.inl rfl,rfl⟩
    cases j
    · exact Bool.noConfusion (congrArg Prod.fst bad)
    · exact Bool.noConfusion (congrArg Prod.snd bad)

theorem settles_without_identification :
    let readings : Info S := fun b => ∃ j, b = shift j
    let surviving := learn readings evidence
    Fixes surviving (shift false) (existsAt false) ∧
    ¬∃ e, Fixes surviving (shift false) (earlierOwn false e) := by
  refine ⟨⟨⟨⟨false,rfl⟩,(either_token false).2.1⟩,?_⟩,?_⟩
  · rintro _ ⟨⟨j,rfl⟩,_⟩
    exact (either_token j).2.2.2.1
  · rintro ⟨e,h⟩
    have counter := (either_token (!e)).2.2.2.2.2.1
    rw [Bool.not_not] at counter
    exact counter (h.2 _ ⟨⟨!e,rfl⟩,(either_token (!e)).2.1⟩)

end Recollection

end Philosophy.Arguments.Cogito
