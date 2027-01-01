module

public import Philosophy.Arguments.Implicature.Reconstruction

/-!
# Grice — Conversational implicature

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Implicature

/-!
## Alternative premises

Can question-based relevance alone distinguish the two symmetric competitors?
-/

namespace Alternatives
open Reconstruction Reconstruction.Reports
variable {W Q : Type}
def relevant (cell : W → Q) (p : Claim W) :=
  ∀ x y, cell x = cell y → (p x ↔ p y)

theorem difference (cell : W → Q) (p q : Claim W)
    (a : relevant cell p) (b : relevant cell q) :
    relevant cell (fun w => p w ∧ ¬ q w) :=
  fun x y e => and_congr (a x y e) (not_congr (b x y e))

def eligible (cell : World → Q) (allowPart : Prop) : Menu World :=
  fun r => (r = allRead ∨ (allowPart ∧ r = part)) ∧ relevant cell r

theorem structural (cell : World → Q) (s : relevant cell someRead)
    (a : relevant cell allRead) (allowPart : Prop) (w : World) :
    Heard (eligible cell allowPart) (only allRead) someRead w ↔
      part w ∧ ¬ allowPart := by
  by_cases h : allowPart
  · have e : eligible cell allowPart = both := by
      funext r
      apply propext
      constructor
      · rintro ⟨u|⟨_,u⟩,_⟩
        · exact Or.inl u
        · exact Or.inr u
      · rintro (rfl|rfl)
        · exact ⟨Or.inl rfl,a⟩
        · exact ⟨Or.inr ⟨h,rfl⟩,difference cell _ _ s a⟩
    rw [e]
    exact ⟨fun k => (symmetry.2 w k).elim,fun k => (k.2 h).elim⟩
  · have e : eligible cell allowPart = only allRead := by
      funext r
      apply propext
      constructor
      · rintro ⟨u|⟨v,_⟩,_⟩
        · exact u
        · exact (h v).elim
      · rintro (rfl : r = allRead)
        exact ⟨Or.inl rfl,a⟩
    rw [e,scalar scale]
    exact ⟨fun k => ⟨k,h⟩,fun k => k.1⟩

theorem limited (cell : World → Q) (allowPart : Prop) :
    Heard (eligible cell allowPart) emptyMenu someRead (true,true) :=
  (no_competence ..).mpr (Or.inl rfl)

def topic (w : World) : Nat := w.1.toNat + w.2.toNat
theorem context :
    relevant topic someRead ∧ relevant topic allRead ∧
    topic (true,false) = topic (false,true) := by
  refine ⟨?_,?_,rfl⟩ <;> rintro ⟨a,b⟩ ⟨c,d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;> simp [someRead,allRead,topic]
end Alternatives

/-!
## Boundary case

When can a hearer discard an alternative that would answer the question, even if the speaker
knows no single stronger detail?
-/

namespace Boundary
open Reconstruction
variable {W A : Type}

def Visible (p q r : Claim W) : Prop :=
  ∀ u v, (p u ↔ p v) → (q u ↔ q v) → (r u ↔ r v)

def without (r q : Claim W) : Claim W := fun x => r x ∧ ¬ q x

theorem closure (p q r : Claim W) (sub : Entails r p)
    (live : ∃ x, r x ∧ ¬ q x) :
    Visible p q (without r q) ↔ ∀ x, p x → q x ∨ r x := by
  constructor
  · intro vis x hx
    by_cases yes : q x
    · exact Or.inl yes
    obtain ⟨y,hy,no⟩ := live
    exact Or.inr ((vis y x (iff_of_true (sub y hy) hx) (iff_of_false no yes)).mp ⟨hy,no⟩).1
  intro cover u v same left
  constructor
  · rintro ⟨h,no⟩
    have n := mt left.mpr no
    exact ⟨(cover v (same.mp (sub u h))).resolve_left n,n⟩
  rintro ⟨h,no⟩
  have n := mt left.mp no
  exact ⟨(cover u (same.mpr (sub v h))).resolve_left n,n⟩

def hearBoth (q r : Claim W) : Menu W := fun a => a = q ∨ a = r

theorem undercut {p q r : Claim W} (sq : stronger q p) (sr : stronger r p)
    (cover : ∀ x, p x → q x ∨ r x) (w : W) :
    ¬ Heard (hearBoth q r) (only q) p w := by
  rintro ⟨e,_,say,settled⟩
  exact competing say (Or.inr rfl) sr cover
    ((strengthening say (Or.inl rfl) sq).mpr (settled q rfl))

abbrev World (A : Type) := A → Prop
def anyOne : Claim (World A) := fun w => ∃ a, w a
def met (a : A) : Claim (World A) := fun w => w a

theorem plain_fails {a b : A} (ne : a ≠ b) :
    ¬ Visible anyOne (met a) (met b) := by
  intro v
  have h := v (fun _ => True) (fun i => i = a)
    (iff_of_true ⟨a,True.intro⟩ ⟨a,rfl⟩) (iff_of_true True.intro rfl)
  exact ne (h.mp True.intro).symm

theorem third_option {a b : A} (ne : a ≠ b) :
    Visible anyOne (met a) (without (met b) (met a)) ↔ ∀ i, i = a ∨ i = b := by
  rw [closure anyOne (met a) (met b) (fun _ h => ⟨b,h⟩) ⟨fun i => i = b,rfl,ne⟩]
  constructor
  · intro h i
    exact (h (fun j => i = j) ⟨i,rfl⟩)
  rintro h w ⟨i,hi⟩
  rcases h i with rfl | rfl
  · exact Or.inl hi
  exact Or.inr hi

def Allowed (a : A) := ∀ b, b ≠ a → ¬ Visible anyOne (met a) (without (met b) (met a))

theorem binary :
    ¬ Allowed false ∧ ¬ Visible anyOne (met false) (met true) ∧
    ∀ w, ¬ Heard (hearBoth (met false) (met true)) (only (met false)) anyOne w := by
  refine ⟨fun h => h true (by decide)
    ((third_option (by decide : false ≠ true)).mpr (by intro i; cases i <;> simp)),
    plain_fails (by decide),?_⟩
  apply undercut
  · exact ⟨fun _ h => ⟨false,h⟩, fun bad => Bool.false_ne_true
      (bad (fun i => i = true) ⟨true,rfl⟩)⟩
  · exact ⟨fun _ h => ⟨true,h⟩, fun bad => Bool.false_ne_true
      ((bad (fun i => i = false) ⟨false,rfl⟩).symm)⟩
  rintro w ⟨i,hi⟩
  cases i
  · exact Or.inl hi
  exact Or.inr hi

inductive Place where | near | farA | farB | north
open Place

def south : Claim Place := fun x => x ≠ north
def far : Claim Place := fun x => x ≠ near
def grouped : Claim Place := fun x => south x ∧ far x
def named (x : Place) : Claim Place := fun y => y = x
def towns : Menu Place := fun q => ∃ x, south x ∧ q = named x

def townPlus (claim : Claim Place) : Menu Place := fun q => towns q ∨ q = claim

def purpose (p d e : Claim W) := K e p ∧ (Decides e d → Decides p d)

theorem no_town : Answer towns south grouped := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro q ⟨x,_,rfl⟩ k
  have a : farA = x := k farA ⟨(by intro h; cases h),by intro h; cases h⟩
  have b : farB = x := k farB ⟨(by intro h; cases h),by intro h; cases h⟩
  cases a.trans b.symm

theorem south_open : ¬ Decides south far := by
  rintro (yes|no)
  · exact yes near (by intro h; cases h) rfl
  exact no farA (by intro h; cases h) (by intro h; cases h)

theorem region :
    Answer (townPlus far) south grouped ∧ Decides grouped far ∧
    ¬ purpose south far grouped ∧ ¬ Answer (townPlus grouped) south grouped ∧
    Heard (townPlus far) (only far) south farA ∧
    ¬ Heard (townPlus grouped) (only far) south farA := by
  have ok : Answer (townPlus far) south grouped := by
    refine ⟨no_town.1,?_⟩
    rintro q (town|rfl) k sub
    · exact no_town.2 q town k sub
    exact False.elim (sub north (by intro h; cases h) rfl)
  have sub : stronger grouped south := ⟨fun _ h => h.1,fun e =>
    (e near (by intro h;cases h)).2 rfl⟩
  have farKnown : K grouped far := fun _ h => h.2
  have here : grouped farA := ⟨(by intro h;cases h),by intro h;cases h⟩
  refine ⟨ok,Or.inl farKnown,fun h => south_open (h.2 (Or.inl farKnown)),
    fun h => primary h (Or.inr rfl) sub (fun _ a => a),
    ⟨grouped,here,ok,?_⟩,?_⟩
  · rintro _ (eq : _ = far)
    rw [eq]
    exact Or.inl farKnown
  rintro ⟨e,actual,ans,dec⟩
  have all := (dec far rfl).resolve_right (fun no => no farA actual here.2)
  exact primary ans (Or.inr rfl) sub (fun x h => ⟨ans.1 x h,all x h⟩)

theorem unresolved :
    Answer (townPlus grouped) south south ∧ purpose south far south ∧
    Heard (townPlus grouped) emptyMenu south farA :=
  ⟨⟨fun _ h => h,fun _ _ h _ => h⟩,⟨fun _ h => h,fun h => h⟩,
    (no_competence ..).mpr (by intro h; cases h)⟩

theorem already_settled :
    purpose grouped far (named farA) ∧ ¬ Answer towns grouped (named farA) := by
  constructor
  · refine ⟨?_,fun _ => Or.inl (fun _ h => h.2)⟩
    rintro _ rfl
    exact ⟨(by intro h; cases h),by intro h; cases h⟩
  intro say
  have sub : stronger (named farA) grouped := by
    refine ⟨?_,fun h => ?_⟩
    · rintro _ rfl
      exact ⟨(by intro h; cases h),by intro h; cases h⟩
    have no : farB = farA := h _ ⟨(by intro h;cases h),by intro h;cases h⟩
    cases no
  exact primary say ⟨farA,(by intro h;cases h),rfl⟩ sub (fun _ h => h)

inductive Name where | mary | sue | tom
open Name

inductive Phrase where | atom (n : Name) | join (a b : Phrase)
open Phrase
def denotes : Phrase → Claim (World Name)
  | atom a => met a
  | join a b => fun w => denotes a w ∨ denotes b w

def earlier := join (atom mary) (atom sue)
def rest := join (atom sue) (atom tom)
def leftTree := join earlier (atom tom)
def rightTree := join (atom mary) rest

inductive Part : Phrase → Phrase → Prop where
  | self (p) : Part p p
  | left {x a b} : Part x a → Part x (join a b)
  | right {x a b} : Part x b → Part x (join a b)

inductive Edit : Phrase → Phrase → Prop where
  | direct {p q} : Part p q → Edit p q
  | inside {a b c d} : Edit a c → Edit b d → Edit (join a b) (join c d)

def Restriction (available : Phrase → Prop) (exhaustive : Bool) :=
  ∀ q, available q → q ≠ atom mary → q ≠ leftTree → q ≠ rightTree →
    ¬ Visible anyOne (met mary) (if exhaustive then without (denotes q) (met mary) else denotes q)

theorem two_parses (w : World Name) :
    (denotes leftTree w ↔ anyOne w) ∧ (denotes rightTree w ↔ anyOne w) := by
  have h : anyOne w ↔ w mary ∨ w sue ∨ w tom := by
    constructor
    · rintro ⟨i,wi⟩
      cases i <;> simp [wi]
    rintro (a|a|a)
    · exact ⟨mary,a⟩
    · exact ⟨sue,a⟩
    exact ⟨tom,a⟩
  simp [leftTree,rightTree,earlier,rest,denotes,met,h,or_assoc]

theorem small_grammar :
    Restriction (fun q => Part q leftTree) true ∧
    ¬ Restriction (fun q => Part q rightTree) true ∧
    ¬ Restriction (fun q => Edit q leftTree) true := by
  have lost : Visible anyOne (met mary) (without (denotes rest) (met mary)) :=
    (closure _ _ _ (fun w h => (two_parses w).2.mp (Or.inr h))
      ⟨fun i => i = sue,Or.inl rfl,by intro eq; cases eq⟩).mpr
      (fun w h => (two_parses w).2.mpr h)
  have no (q : Phrase)
      (yes : denotes q (fun i => i = sue))
      (neg : ¬ denotes q (fun i => i = tom)) :
      ¬ Visible anyOne (met mary) (without (denotes q) (met mary)) := by
    intro h
    have eq := h (fun i => i = sue) (fun i => i = tom)
      (iff_of_true ⟨sue,rfl⟩ ⟨tom,rfl⟩)
      (iff_of_false (by intro e; cases e) (by intro e; cases e))
    exact neg (eq.mp ⟨yes,by intro e;cases e⟩).1
  refine ⟨?_, ?_, ?_⟩
  · intro q member notM notL _
    cases member with
    | self => exact False.elim (notL rfl)
    | left start =>
      cases start with
      | self =>
        exact no earlier (Or.inr rfl) (by simp [earlier,denotes,met])
      | left m => cases m; exact False.elim (notM rfl)
      | right s =>
        cases s
        exact no (atom sue) rfl (by simp [denotes,met])
    | right t =>
      cases t
      intro h
      have bad := (third_option (show mary ≠ tom by intro eq; cases eq)).mp h sue
      cases bad <;> contradiction
  · intro h
    exact h rest (.right (.self _)) (by intro e;cases e) (by intro e;cases e)
      (by intro e;cases e) lost
  intro h
  have made : Edit rest leftTree :=
    .inside (.direct (.right (.self _))) (.direct (.self _))
  exact h rest made (by intro e;cases e) (by intro e;cases e)
    (by intro e;cases e) lost
theorem edit_cases {q : Phrase} (h : Edit q leftTree) :
    q = leftTree ∨ q = earlier ∨ q = atom mary ∨ q = atom sue ∨ q = atom tom ∨
    q = join (atom mary) (atom tom) ∨ q = rest := by
  cases h with
  | direct p =>
    cases p with
    | self => simp
    | left e =>
      cases e with
      | self => simp
      | left m => cases m; simp
      | right s => cases s; simp
    | right t => cases t; simp
  | inside e t =>
    cases t with
    | direct u =>
      cases u
      cases e with
      | direct a =>
        cases a with
        | self => simp [leftTree]
        | left m => cases m; simp
        | right s => cases s; simp [rest]
      | inside m s =>
        cases m with
        | direct a =>
          cases a
          cases s with
          | direct b =>
            cases b
            simp [leftTree,earlier]

theorem raw_edit : Restriction (fun q => Edit q leftTree) false := by
  intro q h nm nl _
  simp only [Bool.false_eq_true,ite_false]
  have plain (z : Phrase) (yes : denotes z (fun _ => True))
      (no : ¬ denotes z (fun i => i = mary)) : ¬ Visible anyOne (met mary) (denotes z) :=
    fun v => no ((v (fun _ => True) (fun i => i = mary)
      (iff_of_true ⟨mary,True.intro⟩ ⟨mary,rfl⟩) (iff_of_true True.intro rfl)).mp yes)
  have other (a b : Name) (na : a ≠ mary) (nb : b ≠ mary) (ab : a ≠ b) :
      ¬ Visible anyOne (met mary) (denotes (join (atom mary) (atom a))) := by
    intro v
    have eq := v (fun i => a = i) (fun i => b = i)
      (iff_of_true ⟨a,rfl⟩ ⟨b,rfl⟩) (iff_of_false na nb)
    exact ab (eq.mp (Or.inr rfl) |>.resolve_left nb).symm
  rcases edit_cases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (nl rfl).elim
  · exact other sue tom (by intro e;cases e) (by intro e;cases e) (by intro e;cases e)
  · exact (nm rfl).elim
  · exact plain_fails (by intro e;cases e)
  · exact plain_fails (by intro e;cases e)
  · exact other tom sue (by intro e;cases e) (by intro e;cases e) (by intro e;cases e)
  exact plain rest (Or.inl True.intro) (by simp [rest,denotes,met])

theorem conversation :
    Heard (only (met mary)) (only (met mary)) anyOne (fun i => i = sue) ∧
    (∀ w, ¬ Heard (hearBoth (met mary) (denotes rest)) (only (met mary)) anyOne w) ∧
    Heard (hearBoth (met mary) (denotes rest)) emptyMenu anyOne (fun i => i = mary) := by
  have m : stronger (met mary) anyOne :=
    ⟨fun _ h => ⟨mary,h⟩, fun bad => by
      have e : mary = sue := bad (fun i => i = sue) ⟨sue,rfl⟩
      cases e⟩
  have r : stronger (denotes rest) anyOne := by
    refine ⟨fun w h => (two_parses w).2.mp (Or.inr h),?_⟩
    intro bad
    have e := bad (fun i => i = mary) ⟨mary,rfl⟩
    simp [rest,denotes,met] at e
  exact ⟨(scalar m _).mpr ⟨⟨sue,rfl⟩,by intro h;cases h⟩,
    undercut m r (fun w h => (two_parses w).2.mpr h),
    (no_competence ..).mpr ⟨mary,rfl⟩⟩

def useful (p d : Claim W) := hearBoth (fun x => p x ∧ d x) (without p d)

theorem precise (p d e : Claim W) (inh : ∃ x, e x) :
    purpose p d e ↔ Answer (useful p d) p e := by
  obtain ⟨x,hx⟩ := inh
  constructor
  · rintro ⟨sub,h⟩
    refine ⟨sub,?_⟩
    rintro _ (rfl|rfl) k _ y hy
    · have yes := h (Or.inl (fun z hz => (k z hz).2))
      exact ⟨hy,yes.resolve_right (fun no => no x (sub x hx) (k x hx).2) y hy⟩
    have no := h (Or.inr (fun z hz => (k z hz).2))
    exact ⟨hy,no.resolve_left (fun yes => (k x hx).2 (yes x (sub x hx))) y hy⟩
  rintro ⟨sub,h⟩
  refine ⟨sub,?_⟩
  rintro (yes|no)
  · have a := h _ (Or.inl rfl) (fun z hz => ⟨sub z hz,yes z hz⟩) (fun _ h => h.1)
    exact Or.inl (fun y hy => (a y hy).2)
  have b := h _ (Or.inr rfl) (fun z hz => ⟨sub z hz,no z hz⟩) (fun _ h => h.1)
  exact Or.inr (fun y hy => (b y hy).2)

open Reports in
theorem editorial :
    (∀ w, ¬ Heard (useful someRead allRead) (only allRead) someRead w) ∧
    Heard (useful someRead allRead) emptyMenu someRead (true,true) ∧
    Heard (only allRead) (only allRead) someRead (true,false) := by
  refine ⟨?_,(no_competence ..).mpr (.inl rfl),ordinary.1⟩
  rintro w ⟨e,hw,ans,h⟩
  rcases ((precise _ _ _ ⟨w,hw⟩).mpr ans).2 (h allRead rfl) with yes|no
  · exact scale.2 yes
  exact no (true,true) (.inl rfl) ⟨rfl,rfl⟩

end Boundary

/-!
## Related arguments

Does placing a friend somewhere in southern France reveal that the speaker cannot name the
town?
-/

namespace Exchange
open Reconstruction

abbrev Place := Bool × Bool
abbrev Info := Option Place
def evidence (i : Info) (b : Place) := i = none ∨ i = some b
def south (_ : Place) := True
def exactPlace (b : Place) (x : Place) := x = b
def alternatives : Menu Place := fun q => ∃ b, q = exactPlace b
theorem narrow (b : Place) : stronger (exactPlace b) south := by
  refine ⟨fun _ _ => trivial,?_⟩
  intro e
  have bad : (!b.1) = b.1 := congrArg Prod.fst (show (!b.1,b.2) = b from e _ trivial)
  cases h : b.1 <;> simp [h] at bad
theorem literal (i : Info) :
    Answer alternatives south (evidence i) ↔ i = none := by
  constructor
  · intro h
    cases i with
    | none => rfl
    | some b =>
      exfalso
      apply primary h ⟨b,rfl⟩ (narrow b)
      intro x e
      exact (Option.some.inj (e.resolve_left (by simp))).symm
  rintro rfl
  refine ⟨fun _ _ => trivial,?_⟩
  rintro q ⟨b,rfl⟩ k _ x _
  exact k x (.inl rfl)

inductive Msg where
  | broad
  | precise (b : Place)
  | unsure
open Msg
def allowed (extra : Prop) (i : Info) : Msg → Prop
  | broad => K (evidence i) south
  | .precise b => K (evidence i) (exactPlace b)
  | unsure => extra ∧ i = none

variable {D : Type}
def succeeds (extra : Prop) (want : Info → D) (send : Info → Msg) :=
  (∀ i, allowed extra i (send i)) ∧ ∃ read : Msg → D, ∀ i, read (send i) = want i
def plain : Info → Msg
  | none => broad
  | some b => .precise b

theorem truthful (e : Prop) (i : Info) : allowed e i (plain i) := by
  cases i with
  | none => exact fun _ _ => trivial
  | some b =>
    intro x h
    exact (Option.some.inj (h.resolve_left (by simp))).symm

theorem baseline (e : Prop) (want : Info → D) : succeeds e want plain := by
  refine ⟨truthful e,fun m => match m with
    | broad | unsure => want none
    | .precise b => want (some b),?_⟩
  intro i
  cases i <;> rfl

theorem reserved (send : Info → Msg) (h : allowed False none (send none)) :
    send none = broad := by
  cases hm : send none with
  | broad => rfl
  | unsure =>
    rw [hm] at h
    exact False.elim h.1
  | precise b =>
    rw [hm] at h
    exact False.elim ((narrow b).2 (fun x _ => h x (.inl rfl)))

theorem possible (e : Prop) (want : Info → D) (i : Info) :
    (∃ send, succeeds e want send ∧ send i = broad) ↔ e ∨ want i = want none := by
  classical
  constructor
  · rintro ⟨send,⟨h,read,k⟩,y⟩
    by_cases p : e
    · exact .inl p
    have z := h none
    rw [show e = False from propext ⟨p,False.elim⟩] at z
    right
    rw [←k i,←k none,y,reserved send z]
  intro ok
  let s : Info → Msg := fun j => if j = i then broad else
    if e ∧ j = none then unsure else plain j
  let r : Msg → D := fun m => match m with
    | broad => want i
    | unsure => want none
    | .precise b => want (some b)
  refine ⟨s,⟨?_,r,?_⟩,by simp [s]⟩
  · intro j
    simp only [s]
    split
    · exact fun _ _ => trivial
    split
    · assumption
    exact truthful _ _
  intro j
  simp only [s]
  split
  · subst j; rfl
  split
  · rename_i h
    rw [h.2]
  rename_i n
  cases j with
  | none =>
    exact ok.resolve_left (fun h => n ⟨h,rfl⟩)
  | some b => rfl

def advice (i : Info) := i.map Prod.fst
def cautious (i : Info) := (advice i).getD false
theorem aims (p : Place) :
    ((∃ send, succeeds False cautious send ∧ send (some p) = broad) ↔ p.1 = false) ∧
    (∀ e, (∃ send, succeeds e advice send ∧ send (some p) = broad) ↔ e) := by
  simp [possible,cautious,advice]
def alternativesAfter (s : Info → Msg) (m : Msg) (p : Place) :=
  ∃ i, evidence i p ∧ s i = m
def openTrip (s : Info → Msg) (m : Msg) :=
  ∃ p q, alternativesAfter s m p ∧ alternativesAfter s m q ∧ p.1 ≠ q.1
theorem return_to_grice (e : Prop) (s : Info → Msg) (h : succeeds e advice s) (i : Info) :
    openTrip s (s i) ↔ i = none := by
  obtain ⟨r,d⟩ := h.2
  constructor
  · rintro ⟨p,q,⟨u,pu,x⟩,⟨v,qv,y⟩,ne⟩
    have j : advice u = advice i := (d u).symm.trans (by rw [x,d])
    have k : advice v = advice i := (d v).symm.trans (by rw [y,d])
    cases i with
    | none => rfl
    | some t =>
      rcases pu with rfl|rfl <;> rcases qv with rfl|rfl <;> simp [advice] at * <;> grind
  rintro rfl
  exact ⟨(true,true),(false,true),⟨none,.inl rfl,rfl⟩,⟨none,.inl rfl,rfl⟩,by decide⟩
def pooled (i : Info) : Msg := match i with
  | none => unsure
  | some p => if p.1 then broad else precise p
def fail (i : Info) : Msg := match i with
  | none => unsure
  | some _ => broad
theorem compare :
    succeeds True advice pooled ∧
    alternativesAfter pooled broad (true,true) ∧
    alternativesAfter pooled broad (true,false) ∧
    ¬ openTrip pooled broad ∧
    (∀ i, allowed True i (fail i)) ∧ openTrip fail broad ∧
    ¬succeeds True advice fail := by
  have ok : succeeds True advice pooled := by
    refine ⟨?_,fun m => match m with
      | broad => some true
      | unsure => none
      | precise p => some p.1,?_⟩
    · rintro (_|⟨(_|_),b⟩)
      · exact ⟨trivial,rfl⟩
      · exact truthful True (some (false,b))
      exact fun _ _ => trivial
    · rintro (_|⟨(_|_),_⟩) <;> rfl
  have loss : openTrip fail broad :=
    ⟨(true,false),(false,false),⟨some _,.inr rfl,rfl⟩,⟨some _,.inr rfl,rfl⟩,by decide⟩
  refine ⟨ok,⟨some _,.inr rfl,rfl⟩,⟨some _,.inr rfl,rfl⟩,?_,?_,loss,?_⟩
  · intro h
    cases (return_to_grice _ _ ok (some (true,false))).mp h
  · rintro (_|_)
    · exact ⟨trivial,rfl⟩
    exact fun _ _ => trivial
  intro h
  cases (return_to_grice _ _ h (some (true,false))).mp loss
end Exchange

end Philosophy.Arguments.Implicature
end
