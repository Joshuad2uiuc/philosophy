module

public import Philosophy.Arguments.MemoryIdentity.Reconstruction

/-!
# Locke and Reid — Memory and personal identity

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.MemoryIdentity

/-!
## Alternative premises

Can separately available cues rescue the direct memory test if no single cue restores every
link?
-/

namespace Alternatives
open Reconstruction
abbrev Stage := Fin 4
def available (cue : Stage → Stage → Prop) : History Stage where
  time := Fin.val
  recalls x y := x.val = y.val + 1 ∨ (y.val < x.val ∧ cue x y)
  backward := by rintro x y (h | h) <;> omega

theorem necessary (c : Stage → Stage → Prop) (ok : ∃ r, Exact (available c) r) :
    ∀ x y : Stage, y.val+1 < x.val → c x y := by
  have tests := (exact_iff _).mp ok
  have step (u v : Stage) (h : u.val = v.val + 1) := (show (available c).recalls u v from Or.inl h)
  have a := tests.chain (step 2 1 rfl) (step 1 0 rfl)
  have b := tests.chain (step 3 2 rfl) (step 2 1 rfl)
  have d := tests.chain (step 3 2 rfl) a
  intro x y gap
  have split : (x = 2 ∧ y = 0) ∨ (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 0) := by revert gap; revert y; revert x; decide
  rcases split with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (a.resolve_left (by decide)).2
  · exact (b.resolve_left (by decide)).2
  · exact (d.resolve_left (by decide)).2

theorem capacity (c : Stage → Stage → Prop) :
    (∃ r, Exact (available c) r) ↔
    ∀ x y : Stage, y.val+1 < x.val → c x y := by
  refine ⟨necessary c, fun all => ⟨fun _ _ => True, ?_, ?_⟩⟩
  · exact ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
      fun {_ _} h eq => Fin.ext eq, fun _ => trivial⟩
  · intro x y past _
    change y.val < x.val at past
    by_cases eq : x.val = y.val + 1
    · exact Or.inl eq
    exact Or.inr ⟨past, all x y (by omega)⟩

def cue (i : Bool) (x y : Stage) := if i then x.val = 3 ∧ y.val = 0 else x.val = y.val + 2

theorem remote_only :
    (available (cue true)).recalls 3 0 ∧
    ¬ ∃ r, Exact (available (cue true)) r :=
  ⟨Or.inr ⟨by decide, rfl, rfl⟩,
    fun h => (by decide : ¬ (2 : Stage).val = 3) (necessary _ h 2 0 (by decide)).1⟩

theorem separate_cues :
    (∃ r, Exact (available (fun x y => ∃ i, cue i x y)) r) ∧
    ¬ ∃ i r, Exact (available (cue i)) r := by
  constructor
  · apply (capacity _).mpr
    intro x y gap
    by_cases eq : x.val = y.val + 2
    · exact ⟨false, eq⟩
    exact ⟨true, by simp [cue]; omega⟩
  · rintro ⟨i,r,h⟩
    cases i
    · exact (by decide : ¬ (3 : Stage).val = (0 : Stage).val + 2)
        (necessary (cue false) ⟨r,h⟩ 3 0 (by decide))
    · exact remote_only.2 ⟨r,h⟩

end Alternatives

/-!
## Boundary case

Does forgetting the punishment sever the general’s connection to childhood if another childhood
episode is accessible?
-/

namespace Boundary
open Reconstruction
variable {S C : Type}

def drop (h : History S) (source : S → S → C) (c : C) : History S where
  time := h.time
  recalls a b := h.recalls a b ∧ source a b ≠ c
  backward := fun e => h.backward e.1

def Secure (h : History S) (source : S → S → C) (a b : S) :=
  ∀ c r, Admissible (drop h source c) r → r a b

theorem reduced {h : History S} (ok : Consistent h) (source : S → S → C) (c : C) :
    Consistent (drop h source c) := by
  intro a b chain date
  exact ok (smallest (h := drop h source c) (least ok).same (fun _ _ e => Linked.step e.1) chain) date

theorem cut_test {h : History S} (ok : Consistent h) (source : S → S → C) (a b : S) :
    Secure h source a b ↔
      ∀ c (p : S → Prop), p a → ¬ p b →
        ∃ x y, h.recalls x y ∧ source x y ≠ c ∧ ¬ (p x ↔ p y) := by
  constructor
  · intro secure c p ha hb
    apply Classical.byContradiction
    intro fail
    have eq : Equivalence (fun x y => p x ↔ p y) :=
      ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
    have same := smallest eq (h := drop h source c)
      (fun x y e => Classical.byContradiction (fun ne => fail ⟨x,y,e.1,e.2,ne⟩))
      (secure c _ (least (reduced ok source c)))
    exact hb (same.mp ha)
  intro crosses c r good
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,rem,src,sep⟩ := crosses c (r a) (good.same.refl _) no
  have link := good.sufficient (x := x) (y := y) ⟨rem,src⟩
  exact sep ⟨fun h => good.same.trans h link,fun h => good.same.trans h (good.same.symm link)⟩

open Service

theorem one_doubt :
    (∀ r, Admissible reid r → r general boy) ∧
    ¬ Secure reid (fun x _ => x) general boy := by
  refine ⟨brave_officer.2.2.1,?_⟩
  intro h
  obtain ⟨x,y,a,b,diff⟩ := (cut_test reid_consistent (fun x _ => x) _ _).mp h
    officer (fun z => z ≠ boy) (by intro eq; cases eq) (by simp)
  cases x <;> cases y <;> simp [reid,serviceTime] at a b diff

def routes : History Nat where
  time := id
  recalls x y := (x = 3 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 0)
  backward := by simp only [id]; intro x y h; omega

theorem dates : Consistent routes := by
  intro x y _ e
  exact e

def separate (x y : Nat) := (x,y)
def archive (_ y : Nat) := y

theorem independent_cases :
    Secure routes separate 3 0 ∧ ¬ routes.recalls 3 0 ∧
    ¬ ∃ m, ∀ c, (drop routes separate c).recalls 3 m ∧
      (drop routes separate c).recalls m 0 := by
  refine ⟨?_,by simp [routes],?_⟩
  · rintro ⟨u,v⟩ r good
    by_cases one : (3,1) ≠ (u,v) ∧ (1,0) ≠ (u,v)
    · exact good.same.trans (y := 1) (good.sufficient ⟨Or.inl ⟨rfl,Or.inl rfl⟩,one.1⟩)
        (good.sufficient ⟨Or.inr ⟨Or.inl rfl,rfl⟩,one.2⟩)
    simp at one
    have t : (3,2) ≠ (u,v) := by simp; omega
    have b : (2,0) ≠ (u,v) := by simp; omega
    exact good.same.trans (y := 2) (good.sufficient ⟨Or.inl ⟨rfl,Or.inr rfl⟩,t⟩)
      (good.sufficient ⟨Or.inr ⟨Or.inr rfl,rfl⟩,b⟩)
  rintro ⟨m,h⟩
  exact (h (3,m)).1.2 rfl

theorem shared_source :
    ¬ Secure routes archive 3 0 ∧
    (∃ r, Admissible (drop routes archive 0) r ∧ r 3 0) := by
  constructor
  · intro h
    obtain ⟨x,y,e,other,sep⟩ := (cut_test dates archive 3 0).mp h 0 (fun i => i ≠ 0)
      (by decide) (by simp)
    simp [archive,routes] at e other sep
    omega
  exact ⟨fun _ _ => True,⟨⟨fun _ => True.intro,fun _ => True.intro,fun _ _ => True.intro⟩,
    fun _ eq => eq, fun _ => True.intro⟩,True.intro⟩

inductive Event where | punishment | book | standard
inductive Kind where | missing | witness | own
open Event Kind

def date : Event → Service
  | .standard => .officer
  | _ => .boy

def record (story : Kind) : Service → Event → Kind
  | .officer,.punishment | .officer,.book | .general,.standard => .own
  | .general,.book => story
  | _,_ => .missing

def StageView (story : Kind) (counts : Kind → Prop) : History Service where
  time := serviceTime
  recalls x y := serviceTime y < serviceTime x ∧
    ∃ e, date e = y ∧ counts (record story x e)
  backward := fun h => h.1

def firstPerson (k : Kind) := k = own
def anyTrace (k : Kind) := k ≠ missing

def Impute (r : Service → Service → Prop) (x : Service) (e : Event) := r x (date e)
def Access (story : Kind) (x : Service) (e : Event) := firstPerson (record story x e)

theorem stage_criterion (story : Kind) (counts : Kind → Prop)
    (auth : counts own) (empty : ¬ counts missing) :
    (∃ r, Exact (StageView story counts) r) ↔ counts story := by
  have a : (StageView story counts).recalls general officer := ⟨by decide,standard,rfl,auth⟩
  have b : (StageView story counts).recalls officer boy := ⟨by decide,punishment,rfl,auth⟩
  constructor
  · intro ex
    obtain ⟨e,whenE,yes⟩ := (((exact_iff _).mp ex).chain a b).2
    cases e
    · exact False.elim (empty yes)
    · exact yes
    cases whenE
  intro yes
  refine ⟨fun _ _ => True,⟨⟨fun _ => True.intro,fun _ => True.intro,fun _ _ => True.intro⟩,
    ?_, fun _ => True.intro⟩,?_⟩
  · intro x y _ eq
    cases x <;> cases y <;> first | rfl | cases eq
  intro x y earlier _
  cases x <;> cases y <;> simp [StageView,serviceTime] at earlier
  · exact b
  · exact ⟨by decide,book,rfl,yes⟩
  exact a

theorem disputed_book :
    (∃ r, Exact (StageView witness anyTrace) r) ∧
    ¬ (∃ r, Exact (StageView witness firstPerson) r) ∧
    ¬ (∃ r, Exact (StageView missing anyTrace) r) ∧
    (∃ r, Exact (StageView own firstPerson) r) := by
  have any (s : Kind) := stage_criterion s anyTrace (by intro e; cases e) (fun h => h rfl)
  have mine (s : Kind) := stage_criterion s firstPerson rfl (by intro e; cases e)
  exact ⟨(any witness).mpr (by intro e; cases e),
    (fun h => by cases (mine witness).mp h),fun h => ((any missing).mp h) rfl,(mine own).mpr rfl⟩

theorem act_gap (story : Kind) :
    (∃ r, Admissible (StageView story firstPerson) r) ∧
    (∀ r, Admissible (StageView story firstPerson) r →
       Impute r general punishment ∧ ¬ Access story general punishment) ∧
    (Access story general book ↔ story = own) := by
  refine ⟨⟨fun _ _ => True,⟨⟨fun _ => True.intro,fun _ => True.intro,fun _ _ => True.intro⟩,
      ?_,fun _ => True.intro⟩⟩,?_,Iff.rfl⟩
  · intro x y _ eq
    cases x <;> cases y <;> first | rfl | cases eq
  intro r a
  refine ⟨a.same.trans (y := officer) (a.sufficient ?_) (a.sufficient ?_),?_⟩
  · exact ⟨by decide,standard,rfl,rfl⟩
  · exact ⟨by decide,punishment,rfl,rfl⟩
  intro e
  cases e
def common (h : History S) (source : S → S → C) : History S where
  time := h.time
  recalls x y := h.recalls x y ∧ ∀ c, (drop h source c).recalls x y
  backward := fun h => h.1 |> History.backward _

theorem no_fixed_chain (h : History S) (source : S → S → C) {a b : S}
    (path : Linked (common h source) a b) : a = b := by
  induction path with
  | refl => rfl
  | @step x y e => exact False.elim ((e.2 (source x y)).2 rfl)
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k

def file (x y : Service) := (x,y)
theorem resilient_book (story : Kind) (counts : Kind → Prop)
    (auth : counts own) (empty : ¬ counts missing) :
    Secure (StageView story counts) file general boy ↔ counts story := by
  have ok : Consistent (StageView story counts) := by
    intro x y _ eq
    cases x <;> cases y <;> first | rfl | cases eq
  constructor
  · intro stable
    obtain ⟨x,y,e,ne,sep⟩ := (cut_test ok file _ _).mp stable (officer,boy)
      (fun z => z ≠ boy) (by intro h; cases h) (by simp)
    obtain ⟨lt,ev,whenE,h⟩ := e
    cases x <;> cases y <;> simp [serviceTime,file] at lt ne sep
    cases ev
    · exact False.elim (empty h)
    · exact h
    cases whenE
  intro yes c r a
  by_cases bad : file general boy = c
  · subst c
    exact a.same.trans (y := officer)
      (a.sufficient ⟨⟨by decide,standard,rfl,auth⟩, by simp [file]⟩)
      (a.sufficient ⟨⟨by decide,punishment,rfl,auth⟩, by simp [file]⟩)
  exact a.sufficient ⟨⟨by decide,book,rfl,yes⟩,bad⟩
end Boundary

/-!
## Related arguments

When does holding a person answerable for the past revive Reid’s objection to a direct memory
test?
-/

namespace Exchange

open Reconstruction Service
variable {S : Type}

-- A reconstruction of an inference from responsibility to a memory condition.
-- B here marks the past stages containing the deeds at issue.
def ownerPays (h : History S) (B : S → Prop) (r owes : S → S → Prop) :=
  ∀ x y, h.time y < h.time x → B y → r x y → owes x y

def informed (h : History S) (owes : S → S → Prop) :=
  ∀ x y, owes x y → h.recalls x y

def defense (h : History S) (B : S → Prop) :=
  ∃ r owes, Admissible h r ∧ ownerPays h B r owes ∧ informed h owes

theorem marked (h : History S) (B : S → Prop) :
    defense h B ↔ Consistent h ∧
      ∀ x y, h.time y < h.time x → B y → Linked h x y → h.recalls x y := by
  constructor
  · rintro ⟨r,o,a,all,know⟩
    exact ⟨(feasible _).mp ⟨r,a⟩,fun x y lt b l => know x y (all x y lt b (forced a l))⟩
  rintro ⟨ok,check⟩
  exact ⟨Linked h,fun x y => B y ∧ h.recalls x y,least ok,
    fun x y lt b l => ⟨b,check x y lt b l⟩,fun _ _ z => z.2⟩

theorem full_demand (h : History S) :
    defense h (fun _ => True) ↔ LocalTests h := by
  rw [← exact_iff]
  constructor
  · rintro ⟨r,o,a,p,k⟩
    exact ⟨r,a,fun x y lt rel => k _ _ (p x y lt trivial rel)⟩
  rintro ⟨r,a,dir⟩
  exact ⟨r,h.recalls,a,fun _ _ lt _ rel => dir _ _ lt rel,fun _ _ h => h⟩

theorem coverage (B : Service → Prop) : defense reid B ↔ ¬ B boy := by
  rw [marked]
  constructor
  · intro h bad
    exact brave_officer.2.2.2 (h.2 general boy (by decide) bad (brave_officer.2.2.1 _ brave_officer.2.1))
  intro pass
  refine ⟨reid_consistent,?_⟩
  intro x y lt claim _
  cases y with
  | boy => exact (pass claim).elim
  | officer => cases x <;> first | rfl | simp [reid,serviceTime] at lt
  | general => cases x <;> simp [reid,serviceTime] at lt

-- Refuse the move from identity to answerability in every later proceeding.
def accepted (h : History S) (B : S → Prop) (x y : S) := B y ∧ h.recalls x y

theorem limited :
    Admissible reid (Linked reid) ∧
    informed reid (accepted reid (fun _ => True)) ∧
    accepted reid (fun _ => True) general officer ∧
    Linked reid general boy ∧ ¬ accepted reid (fun _ => True) general boy ∧
    ¬ ownerPays reid (fun _ => True) (Linked reid) (accepted reid (fun _ => True)) :=
  ⟨brave_officer.2.1,fun _ _ h => h.2,⟨trivial,rfl⟩,brave_officer.2.2.1 _ brave_officer.2.1,
    fun h => brave_officer.2.2.2 h.2,
    fun p => brave_officer.2.2.2 (p _ _ (by decide) trivial (brave_officer.2.2.1 _ brave_officer.2.1)).2⟩

def day : Option Service → Nat
  | none => 3
  | some x => serviceTime x

def record (revealed : Prop) : History (Option Service) where
  time := day
  recalls x y := match x,y with
    | some a,some b => reid.recalls a b
    | none,some b => b ≠ boy ∨ revealed
    | _,none => False
  backward := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => contradiction
      | some b => cases b <;> decide
    | some a =>
      cases y with
      | none => contradiction
      | some b => exact reid.backward (x := a) (y := b) h

theorem old_gap (p : Prop) :
    Consistent (record p) ∧ ¬ ∃ r, Exact (record p) r := by
  constructor
  · have bound (a) : day (some a) < 3 := by cases a <;> decide
    intro x y _ eq
    change day x = day y at eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b => exact (Nat.ne_of_lt (bound b) eq.symm).elim
    | some a =>
      cases y with
      | none => exact (Nat.ne_of_lt (bound a) eq).elim
      | some b => cases a <;> cases b <;> first | rfl | cases eq
  intro h
  exact brave_officer.2.2.2 (((exact_iff _).mp h).chain
    (x := some general) (y := some officer) (z := some boy) rfl rfl)

def judged (h : History S) (dayOf : S) (action : S) :=
  ∃ r owes, Admissible h r ∧ informed h owes ∧
    (r dayOf action → owes dayOf action)

theorem at_trial {h : History S} (ok : Consistent h) (x y : S) :
    judged h x y ↔ (Linked h x y → h.recalls x y) := by
  constructor
  · rintro ⟨r,o,a,k,v⟩ join
    exact k x y (v (forced a join))
  exact fun z => ⟨_,h.recalls,least ok,fun _ _ k => k,z⟩

theorem later (p : Prop) :
    Linked (record p) none (some boy) ∧
    (judged (record p) none (some boy) ↔ p) := by
  have path : Linked (record p) none (some boy) :=
    .trans (.step (b := some officer) (.inl (by simp))) (.step rfl)
  rw [at_trial (old_gap p).1]
  refine ⟨path,fun h => ?_,fun k _ => .inr k⟩
  exact (show boy ≠ boy ∨ p from h path).resolve_left (fun n => n rfl)

-- At judgment the subject may recognize a punishment alone or the deed.
def deedTrial (h : History S) (x y : S) (canOwn : Prop) :=
  ∃ r, Admissible h r ∧ (r x y → canOwn)

theorem orchard (punishment theft : Prop) :
    let h := record (punishment ∨ theft)
    (judged h none (some boy) ↔ punishment ∨ theft) ∧
    (deedTrial h none (some boy) theft ↔ theft) ∧
    ¬ ∃ r, Exact h r := by
  intro h
  refine ⟨(later _).2,⟨?_,fun k => ⟨_,least (old_gap _).1,fun _ => k⟩⟩,(old_gap _).2⟩
  rintro ⟨r,a,k⟩
  exact k (forced a (later _).1)

-- The deed is proved against the same human being. The hidden issue is
-- a genuine lack of consciousness (false) or a pretended one (true).
variable {E : Type}
def human (file : Bool → E) (aware : Bool) :=
  ¬ ∀ w, file w = file aware → w = false

theorem court (file : Bool → E) (aware : Bool) :
    human file aware ↔ aware = true ∨ file true = file false := by
  constructor
  · intro h
    cases aware
    · right
      apply Classical.byContradiction
      intro ne
      apply h
      rintro (_|_) eq
      · rfl
      contradiction
    exact .inl rfl
  rintro (rfl|eq) h
  · cases h true rfl
  cases aware
  · cases h true eq
  cases h true rfl

theorem agreement (file : Bool → E) :
    (∀ a, human file a ↔ a = true) ↔ file true ≠ file false := by
  constructor
  · intro ok same
    exact Bool.false_ne_true ((ok false).mp ((court ..).mpr (.inr same)))
  intro h a
  simp [court,h]

-- A proposed bar to the excuse, even when the absence can be proved.
def bar (file : Bool → E) (a : Bool) (culpableCause : Prop) :=
  human file a ∨ culpableCause

theorem plea (file : Bool → E) :
    (∀ a, bar file a True ↔ human file a) ↔ file true = file false := by
  constructor
  · intro h
    exact ((court ..).mp ((h false).mp (.inr trivial))).resolve_left Bool.false_ne_true
  intro eq a
  simp [bar,court,eq]

def feverRule (ill : Bool) := bar id false (ill = false)

theorem fever :
    human (fun _ => ()) false ∧ ¬ human id false ∧ bar id false True ∧
    feverRule false ∧ ¬ feverRule true ∧
    ¬ ∃ rule : Prop → Prop, ∀ ill, feverRule ill ↔ rule True := by
  have lost : ¬ human id false := by simp [court]
  have one : feverRule false := .inr rfl
  have two : ¬ feverRule true := fun h => h.elim lost (by simp)
  refine ⟨(court ..).mpr (.inr rfl),lost,.inr trivial,one,two,?_⟩
  rintro ⟨_,h⟩
  exact two ((h true).mpr ((h false).mp one))

theorem disclosure :
    let h := record True
    (∀ r, Admissible h r → r none (some boy)) ∧
    judged h none (some boy) ∧
    ¬ deedTrial h none (some boy) False ∧ deedTrial h none (some boy) True ∧
    human (fun _ => ()) false ∧ ¬ human id false := by
  intro h
  exact ⟨fun _ a => forced a (later True).1, (later True).2.mpr trivial,
    fun z => z.elim fun _ k => k.2 (forced k.1 (later True).1),
    ⟨_,least (old_gap _).1,fun _ => trivial⟩,fever.1,fever.2.1⟩

-- Replace consciousness by the corresponding public test in the unrestricted
-- demand. As in the initial model there is one relevant item per stage.
def publicDemand (h : History S) (file : Bool → E) :=
  ∃ r owes, Admissible h r ∧ ownerPays h (fun _ => True) r owes ∧
    ∀ x y, owes x y → ∃ a, (a = true ↔ h.recalls x y) ∧ human file a

theorem transfer (h : History S) (file : Bool → E) :
    publicDemand h file ↔
      Consistent h ∧ (file true = file false ∨ LocalTests h) := by
  constructor
  · rintro ⟨r,o,a,charges,checks⟩
    refine ⟨(feasible _).mp ⟨r,a⟩,?_⟩
    by_cases same : file true = file false
    · exact .inl same
    right
    apply (full_demand _).mp
    refine ⟨r,o,a,charges,?_⟩
    intro x y ow
    obtain ⟨b,k,w⟩ := checks x y ow
    exact k.mp (((agreement _).mpr same _).mp w)
  rintro ⟨ok,same|good⟩
  · refine ⟨Linked h,fun x y => h.time y < h.time x ∧ Linked h x y,
      least ok,fun _ _ lt _ link => ⟨lt,link⟩,?_⟩
    intro x y _
    by_cases seen : h.recalls x y
    · exact ⟨true,by simp [seen],(court ..).mpr (.inl rfl)⟩
    exact ⟨false,by simp [seen],(court ..).mpr (.inr same)⟩
  obtain ⟨r,o,a,c,k⟩ := (full_demand _).mpr good
  exact ⟨r,o,a,c,fun x y ow =>
    ⟨true,⟨fun _ => k x y ow,fun _ => rfl⟩,(court ..).mpr (.inl rfl)⟩⟩

theorem recheck (file : Bool → E) :
    publicDemand reid file ↔ file true = file false := by
  rw [transfer,← exact_iff]
  simp [reid_consistent,brave_officer.1]

-- A rebuttable presumption only settles the remaining uncertainty.
def presume (file : Bool → E) (voluntary : Prop) (a : Bool) :=
  (∀ w, file w = file a → w = true) ∨ (voluntary ∧ human file a)

theorem voluntary (file : Bool → E) (a : Bool) :
    (presume file True a ↔ human file a) ∧
    (presume file False a ↔ a = true ∧ file true ≠ file false) := by
  constructor
  · exact ⟨fun h => h.elim (fun k n => Bool.false_ne_true ((n a rfl).symm.trans (k a rfl)))
      (fun s => s.2),fun k => .inr ⟨trivial,k⟩⟩
  simp only [presume,false_and,or_false]
  constructor
  · intro h
    have eq := h a rfl
    subst a
    exact ⟨rfl,fun k => Bool.false_ne_true (h false k.symm)⟩
  rintro ⟨rfl,k⟩ (_|_) h
  · exact (k h.symm).elim
  rfl

theorem letters :
    presume (fun _ => ()) True false ∧ ¬ presume (fun _ => ()) False false ∧
    ¬ presume id True false ∧ bar id false True ∧ presume id False true := by
  simp [fun f a => (voluntary (E := Unit) f a).1,fun f a => (voluntary (E := Unit) f a).2,
        (voluntary id false).1,(voluntary id true).2,bar,court]

end Exchange

end Philosophy.Arguments.MemoryIdentity
end
