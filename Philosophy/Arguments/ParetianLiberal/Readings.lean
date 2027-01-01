module

public import Philosophy.Arguments.ParetianLiberal.Reconstruction

/-!
# Sen — The impossibility of a Paretian liberal

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ParetianLiberal

/-!
## Alternative premises

Does private control of an action entail authority over the resulting social comparison?
-/

namespace Alternatives
open Reconstruction
abbrev State := Bool × Bool
def own (i : Bool) (x : State) := if i then x.2 else x.1
def setBit (i b : Bool) (x : State) := if i then (x.1,b) else (b,x.2)

theorem unilateral :
    (∀ i b x, own i (setBit i b x) = b ∧ own (!i) (setBit i b x) = own (!i) x) ∧
    (∀ x y, setBit true y.2 (setBit false y.1 x) = y) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro i b x
  cases i <;> exact ⟨rfl,rfl⟩

-- Each player gains one for defecting and two for the other's cooperation.
def dilemma : Profile Bool State :=
  scored fun i x => (own i x).toNat + (if own (!i) x then 0 else 2)

theorem incentives :
    Ordered dilemma ∧
    (∀ i x, dilemma i (setBit i true x) (setBit i false x)) ∧
    AllPrefer dilemma (false,false) (true,true) := by
  refine ⟨admissible _,?_,?_⟩
  · rintro i ⟨a,b⟩
    cases i <;> cases a <;> cases b <;> simp [dilemma,scored,setBit,own]
  · intro i
    cases i <;> simp [dilemma,scored,own]

def enforce (r : Relation State) :=
  ∀ i x, dilemma i (setBit i true x) (setBit i false x) →
    r (setBit i true x) (setBit i false x)

theorem ranking_conflict (r : Relation State) (respect : enforce r)
    (pareto : ∀ x y, AllPrefer dilemma x y → r x y) : ¬ Chooses r := by
  have gain := incentives.2.1
  have a : r (true,true) (true,false) := respect true (true,false) (gain _ _)
  have b : r (true,false) (false,false) := respect false (false,false) (gain _ _)
  exact cycle a (pareto _ _ incentives.2.2) (fun _ => b) (fun h => (h rfl).elim)

theorem ranking_control :
    Social (AllPrefer : Rule Bool State) ∧ Pareto (AllPrefer : Rule Bool State) ∧
    ¬ enforce (AllPrefer dilemma) :=
  ⟨fun _ ok => has_choice (strict_pareto false ok),fun _ _ _ _ h => h,
    fun h => ranking_conflict _ h (fun _ _ e => e) (has_choice (strict_pareto false incentives.1))⟩
end Alternatives

/-!
## Boundary case

Can both readers hold their individual powers yet reach an outcome both rank below another
available one?
-/

namespace Boundary
open Reconstruction

variable {X S : Type}

def equilibrium (p : Profile Bool X) (g : S → S → X) (a b : S) :=
  (∀ u, ¬ p false (g u b) (g a b)) ∧ (∀ v, ¬ p true (g a v) (g a b))

def consent (deal fallback : X) (u v : Bool) :=
  if u && v then deal else fallback

theorem signatures (p : Profile Bool X) (ok : Ordered p) (x y : X)
    (prefer : AllPrefer p x y) (a b : Bool) :
    equilibrium p (consent x y) a b ↔ a = b := by
  have dn : ∀ i, ¬ p i y x := fun i h => (ok i).1.1 y ((ok i).1.2 _ _ _ h (prefer i))
  have xx := fun i => (ok i).1.1 x
  have yy := fun i => (ok i).1.1 y
  cases a <;> cases b <;> simp [equilibrium,Bool.forall_bool,consent,xx,yy,dn,prefer false,prefer true]

abbrev Pair := Bool × Bool
-- A true bit is defection. Cooperation by the OTHER earns two.
def scores : Profile Bool Pair := scored fun i s =>
  if i then s.2.toNat + 2*(!s.1).toNat else s.1.toNat + 2*(!s.2).toNat

def baseGame (a b : Bool) := (a,b)
def CC : Pair := (false,false)
def DD : Pair := (true,true)
def DC : Pair := (true,false)

theorem original (a b : Bool) :
    (equilibrium scores baseGame a b ↔ a = true ∧ b = true) ∧
    AllPrefer scores CC DD ∧ scores false DC CC ∧ scores true DD DC := by
  cases a <;> cases b <;>
    simp [equilibrium,baseGame,AllPrefer,Bool.forall_bool,scores,scored,CC,DC,DD]

-- Keep both old actions. A signature defaults to defection without a partner.
def pact (a b : Option Bool) : Pair :=
  if a = none ∧ b = none then CC else (a.getD true,b.getD true)

theorem old_moves (a b : Bool) : pact (some a) (some b) = baseGame a b := rfl

theorem menu (p : Option Bool → Prop) :
    (∀ s, p s) ↔ p none ∧ p (some false) ∧ p (some true) := by
  refine ⟨fun h => ⟨h _,h _,h _⟩, ?_⟩
  rintro ⟨a,b,c⟩ (_ | (_ | _))
  · exact a
  · exact b
  · exact c

theorem with_option (a b : Option Bool) :
    equilibrium scores pact a b ↔
      (a = none ∧ b = none) ∨ (a = some true ∧ b = some true) := by
  rcases a with (_ | (_ | _)) <;> rcases b with (_ | (_ | _)) <;>
    simp [equilibrium,menu,pact,CC,scores,scored]

theorem joint_test (a b : Option Bool) :
    (equilibrium scores pact a b ∧ ¬ ∃ c d, AllPrefer scores (pact c d) (pact a b)) ↔
      a = none ∧ b = none := by
  rw [with_option]
  constructor
  · rintro (⟨h | ⟨rfl,rfl⟩,no⟩)
    · exact h
    · exact (no ⟨none,none,(original true true).2.1⟩).elim
  · rintro ⟨rfl,rfl⟩
    refine ⟨.inl ⟨rfl,rfl⟩,?_⟩
    rintro ⟨(_ | (_ | _)),(_ | (_ | _)),h⟩ <;>
      simp [AllPrefer,Bool.forall_bool,scores,scored,pact,CC] at h

theorem remains (f : Rule Bool Pair) (pa : Pareto f)
    (one : Power f false DC CC) (two : Power f true DD DC) :
    ¬ Chooses (f scores) := by
  have ok : Ordered scores := admissible _
  obtain ⟨_,best,x,y⟩ := original true true
  exact cycle (one _ ok x) (two _ ok y) (fun _ => pa _ ok _ _ best)
    (fun h => (h rfl).elim)

open Book

-- Withdrawal by the first reader returns to the separately specified outside outcome.
def release (outside : Book) (stays : Bool) : Book :=
  if stays then first else outside

theorem book_choice (outside : Book) :
    (¬ readers false (release outside false) (release outside true)) ↔
      outside ≠ neither := by
  cases outside <;> simp [readers,scored,release]

theorem book_return :
    AllPrefer readers first second ∧
    equilibrium readers (consent first second) true true ∧
    equilibrium readers (consent first second) false false ∧
    readers false neither first ∧ readers true second neither ∧
    ¬ AllPrefer readers neither first ∧
    ¬ AllPrefer readers second neither ∧
    Chooses (AllPrefer readers) := by
  have ok : Ordered readers := admissible _
  have prefer : AllPrefer readers first second := by
    intro i; cases i <;> simp [readers,scored]
  exact ⟨prefer,(signatures _ ok _ _ prefer _ _).mpr rfl,
    (signatures _ ok _ _ prefer _ _).mpr rfl,
    (by simp [readers,scored]),(by simp [readers,scored]),
    (by intro h; have y := h true; simp [readers,scored] at y),
    (by intro h; have y := h false; simp [readers,scored] at y),
    has_choice (strict_pareto false ok)⟩

theorem single_direction (f : Rule Bool Book) (pa : Pareto f)
    (veto : Power f false neither first) (read : Power f true second neither) :
    ¬ Chooses (f readers) := by
  have ok : Ordered readers := admissible _
  obtain ⟨best,_,_,no,yes,_⟩ := book_return
  exact cycle (veto _ ok no) (read _ ok yes) (fun _ => pa _ ok _ _ best)
    (fun h => (h rfl).elim)

-- One copy. Each requests it or declines. If both request it, priority decides.
def access (firstPriority a b : Bool) : Book :=
  if a && b then (if firstPriority then first else second)
  else if a then first else if b then second else neither

theorem unilateral (priority : Bool) :
    access priority true false = first ∧
    access priority false true = second ∧
    access priority false false = neither ∧
    (∀ b, access priority false b ≠ first) ∧
    (∀ a, access priority a false ≠ second) := by
  cases priority <;> simp [access,Bool.forall_bool]

theorem priority_result (priority a b : Bool) :
    equilibrium readers (access priority) a b ↔ a = priority ∧ b = true := by
  cases priority <;> cases a <;> cases b <;>
    simp [equilibrium,Bool.forall_bool,access,readers,scored]

theorem priority_cost :
    equilibrium readers (access true) true true ∧
    equilibrium readers (access false) false true ∧
    AllPrefer readers (access true true true) (access false false true) ∧
    Chooses (AllPrefer readers) :=
  ⟨(priority_result _ _ _).mpr ⟨rfl,rfl⟩,(priority_result _ _ _).mpr ⟨rfl,rfl⟩,
    book_return.1,book_return.2.2.2.2.2.2.2⟩

-- Hammond section 5, singleton outcomes and deterministic games.
-- The controlled player's move is always the first argument of g.
def alpha (g : Bool → Bool → Book) (x y : Book) : Prop :=
  ∃ fixed, ∀ a b, g a b = y → g fixed b = x

def beta (g : Bool → Bool → Book) (x y : Book) : Prop :=
  ∀ a b, g a b = y → ∃ response, g response b = x

theorem relative_powers (priority : Bool) :
    alpha (fun b a => access priority a b) second neither ∧
    (alpha (access priority) neither first ↔ priority = false) ∧
    (beta (access priority) neither first ↔ priority = false) := by
  cases priority <;>
    simp [alpha,beta,Bool.exists_bool,Bool.forall_bool,access]

theorem strategic_return :
    alpha (access false) neither first ∧
    alpha (fun b a => access false a b) second neither ∧
    equilibrium readers (access false) false true ∧
    AllPrefer readers (access false true false) (access false false true) ∧
    Chooses (AllPrefer readers) ∧
    ¬ Power (@AllPrefer Bool Book) false neither first ∧
    ¬ Power (@AllPrefer Bool Book) true second neither := by
  have ok : Ordered readers := admissible _
  obtain ⟨_,_,_,no,yes,noUnanimity,notAll,ch⟩ := book_return
  exact ⟨(relative_powers false).2.1.mpr rfl,(relative_powers false).1,
    priority_cost.2.1,book_return.1,ch,
    fun h => noUnanimity (h _ ok no),fun h => notAll (h _ ok yes)⟩
end Boundary

/-!
## Related arguments

Can protecting personal comparisons coexist with unanimity once the readers take account of one
another’s choices?
-/

namespace Exchange
open Reconstruction Reconstruction.Book
abbrev Ballot := Profile Bool Book
abbrev Policy := Rule Bool Book

-- Only the two personal pairs have a designated reader.
def join (p : Ballot) (x y : Book) : Prop :=
  match x,y with
  | first, neither | neither, first => p false x y
  | second, neither | neither, second => p true x y
  | _,_ => AllPrefer p x y

def Both (f : Policy) : Prop :=
  Controls f false first neither ∧ Controls f true second neither

theorem grant : Both join ∧ Pareto join := by
  refine ⟨⟨⟨by simp, fun _ _ h => h, fun _ _ h => h⟩,
          ⟨by simp, fun _ _ h => h, fun _ _ h => h⟩⟩, ?_⟩
  intro p _ x y h
  cases x <;> cases y <;> first | exact h | exact h false | exact h true

theorem original : ¬ Social join ∧ ¬ Chooses (join readers) :=
  ⟨liberal_paradox _ grant.2 ⟨false,true,first,neither,second,neither,
    by decide,grant.1.1,grant.1.2⟩, (book_case grant.2 grant.1.1 grant.1.2).2.2.2.2⟩

def Clear (r : Relation Book) : Prop :=
  ¬ (r neither first ∧ r first second ∧ r second neither) ∧
  ¬ (r neither second ∧ r second first ∧ r first neither)

theorem menus {r : Relation Book} (anti : ∀ x y, r x y → ¬ r y x) :
    Chooses r ↔ Clear r := by
  constructor
  · intro m
    exact ⟨fun ⟨a,b,c⟩ => cycle a c (fun _ => b) (fun h => (h rfl).elim) m,
      fun ⟨a,b,c⟩ => cycle a c (fun _ => b) (fun h => (h rfl).elim) m⟩
  intro cl m ne
  apply Classical.byContradiction
  intro bad
  have lost : ∀ x ∈ m, ∃ y ∈ m, r y x := by
    intro x xm
    exact Classical.byContradiction fun h =>
      bad ⟨x,xm,fun y ym yx => h ⟨y,ym,yx⟩⟩
  obtain ⟨x,mem⟩ : ∃ x, x ∈ m := by cases m <;> simp_all
  obtain ⟨y,ym,yx⟩ := lost x mem
  obtain ⟨z,zm,zy⟩ := lost y ym
  obtain ⟨w,_,wz⟩ := lost z zm
  unfold Clear at cl
  grind [Book]

theorem asymmetric {p : Ballot} (ok : Ordered p) : ∀ x y, join p x y → ¬ join p y x := by
  have no : ∀ i x y, p i x y → ¬ p i y x :=
    fun i x y h t => (ok i).1.1 x ((ok i).1.2 _ _ _ h t)
  intro x y
  cases x <;> cases y <;>
    first | exact no false _ _ | exact no true _ _ | exact fun h t => no false _ _ (h false) (t false)

-- Equal personal endpoints yield a strict containment only in the two chains below.
def Modest (r : Relation Book) (own other : Book) : Prop :=
  ¬ (r neither own ∧ r own other) ∧ ¬ (r other own ∧ r own neither)

theorem one_reader {p : Ballot} (ok : Ordered p)
    (h : Modest (p false) first second ∨ Modest (p true) second first) :
    Chooses (join p) := by
  apply (menus (asymmetric ok)).2
  rcases h with h|h
  · exact ⟨fun ⟨a,b,_⟩ => h.1 ⟨a,b false⟩,fun ⟨_,b,c⟩ => h.2 ⟨b false,c⟩⟩
  exact ⟨fun ⟨_,b,c⟩ => h.2 ⟨b true,c⟩,fun ⟨a,b,_⟩ => h.1 ⟨a,b true⟩⟩

def withSecond (r s : Relation Book) : Ballot := fun i => if i then s else r

def reverseReaders : Ballot := scored fun i x =>
  match i,x with
  | true,neither | false,second => 2
  | _,_ => match x with | first => if i then 0 else 1 | second => 1 | neither => 0

theorem uniform {p : Ballot} (ok : Ordered p) :
    (∀ q : Ballot, Ordered q → q false = p false → Chooses (join q)) ↔
    Modest (p false) first second := by
  constructor
  · intro h
    have use : ∀ s : Ballot, Ordered s → Clear (join (withSecond (p false) (s true))) := by
      intro s os
      have ord : Ordered (withSecond (p false) (s true)) := by
        intro i
        cases i
        · exact ok false
        exact os true
      exact (menus (asymmetric ord)).1 (h _ ord rfl)
    constructor
    · rintro ⟨a,b⟩
      apply (use readers (admissible _)).1
      exact ⟨a, fun i => by cases i; exact b; exact Nat.lt_succ_self 1, Nat.lt_succ_self 0⟩
    rintro ⟨a,b⟩
    apply (use reverseReaders (admissible _)).2
    exact ⟨Nat.lt_succ_self 1, fun i => by cases i; exact a; exact Nat.lt_succ_self 0,b⟩
  intro h q oq eq
  exact one_reader oq (.inl (eq.symm ▸ h))

def dissent : Ballot := scored fun i s =>
  match i,s with
  | false,neither | true,first => 2
  | false,second | true,second => 1
  | _,_ => 0

theorem live_opposition :
    Ordered dissent ∧ Modest (dissent false) first second ∧
    dissent false second first ∧ ¬ Respected dissent false first neither ∧
    ¬ Respected dissent true second neither ∧ Chooses (join dissent) := by
  have ord : Ordered dissent := admissible _
  have m : Modest (dissent false) first second := by simp [Modest,dissent,scored]
  exact ⟨ord,m,Nat.lt_succ_self 0,by simp [Respected,dissent,scored,Bool.forall_bool],
    by simp [Respected,dissent,scored,Bool.forall_bool],one_reader ord (.inl m)⟩

def align : Ballot := scored fun i x =>
  match x with
  | neither => 2
  | first => if i then 0 else 1
  | second => if i then 1 else 0

theorem particular :
    Ordered align ∧ ¬ Modest (align false) first second ∧
    ¬ Modest (align true) second first ∧ Chooses (join align) := by
  have ok : Ordered align := admissible _
  refine ⟨ok,?_,?_,(menus (asymmetric ok)).2 ?_⟩ <;>
    simp [Clear,join,AllPrefer,Bool.forall_bool,Modest,align,scored]

-- For a closed relation of rights, add every unanimous edge whose reverse
-- is not forced. Same-direction redundancies preserve A and B.
def combine {X : Type} (r : Relation X) (p : Profile Bool X) : Relation X :=
  fun x y => r x y ∨ (AllPrefer p x y ∧ ¬ r y x)

def priority (p : Ballot) : Relation Book := fun x y =>
  match x,y with
  | first,second => p false first neither ∧ p true neither second
  | second,first => p true second neither ∧ p false neither first
  | first,neither | neither,first => p false x y
  | second,neither | neither,second => p true x y
  | _,_ => False

theorem closed {p : Ballot} (ok : Ordered p) : Strict (priority p) := by
  have a := (asymmetric ok first neither)
  have b := (asymmetric ok second neither)
  simp [join] at a b
  constructor
  · intro x
    cases x <;> simp [priority]
  intro x y z
  cases x <;> cases y <;> cases z <;> simp [priority] <;> grind

def ranked (p : Ballot) := combine (priority p) p

theorem kept : Both ranked := by
  exact ⟨⟨by simp, fun _ _ h => .inl h, fun _ _ h => .inl h⟩,
         ⟨by simp, fun _ _ h => .inl h, fun _ _ h => .inl h⟩⟩

theorem ranked_anti {p : Ballot} (ok : Ordered p) : ∀ x y, ranked p x y → ¬ ranked p y x := by
  have no : ∀ x y, priority p x y → ¬ priority p y x :=
    fun x y h g => (closed ok).1 x ((closed ok).2 _ _ _ h g)
  have anti : ∀ x y, ranked p x y → ¬ ranked p y x := by
    intro x y h k
    rcases h with h|⟨h,u⟩ <;> rcases k with k|⟨k,v⟩
    · exact no x y h k
    · exact v h
    · exact u k
    exact (ok true).1.1 _ ((ok true).1.2 _ _ _ (h true) (k true))
  exact anti

theorem safe : Social ranked := by
  intro p ok
  have anti := ranked_anti ok
  apply (menus anti).2
  constructor
  · rintro ⟨a,b,c⟩
    apply anti _ _ b
    exact .inl ⟨c.elim id (fun g => g.1 true),a.elim id (fun g => g.1 false)⟩
  rintro ⟨a,b,c⟩
  apply anti _ _ b
  exact .inl ⟨c.elim id (fun g => g.1 false),a.elim id (fun g => g.1 true)⟩

theorem cost :
    AllPrefer readers first second ∧ ranked readers second first ∧
    ¬ ranked readers first second ∧ ¬ Pareto ranked := by
  have all : AllPrefer readers first second := by intro i; cases i <;> simp [readers,scored]
  have h : ¬ ranked readers first second := by simp [ranked,combine,priority,readers,scored]
  exact ⟨all,.inl ⟨Nat.lt_succ_self 0,Nat.lt_succ_self 1⟩,h,fun t => h (t _ (admissible _) _ _ all)⟩

def eager : Ballot := scored fun _ x =>
  match x with | first => 2 | second => 1 | neither => 0

theorem gain :
    Ordered eager ∧ ¬ priority eager first second ∧ ¬ priority eager second first ∧
    AllPrefer eager first second ∧ ranked eager first second ∧ Chooses (ranked eager) := by
  have ok : Ordered eager := admissible _
  refine ⟨ok,?_,?_,?_,?_,safe _ ok⟩ <;> simp [ranked,combine,priority,AllPrefer,eager,scored]

def Longer (r : Relation Book) (x : Book) : Prop := ∃ y z, r x y ∧ r y z

open Classical in
noncomputable def height (r : Relation Book) (x : Book) : Nat :=
  if Longer r x then 2 else if ∃ y, r x y then 1 else 0

theorem extend {r : Relation Book} (anti : ∀ x y, r x y → ¬ r y x) (h : Chooses r) :
    ∀ x y, r x y → height r y < height r x := by
  classical
  have c := (menus anti).1 h
  unfold Clear at c
  intro x y xy
  have small : ¬ Longer r y := by
    rintro ⟨z,w,yz,zw⟩
    grind [Book]
  have big : ∃ z, r x z := ⟨y,xy⟩
  by_cases mid : ∃ z, r y z
  · have two : Longer r x := by obtain ⟨z,hz⟩ := mid; exact ⟨y,z,xy,hz⟩
    simp [height,small,two,mid]
  simp [height,small,big,mid]
  split <;> decide

-- Comparing these scores by ≥ supplies a connected transitive weak order.
theorem complete {p : Ballot} (ok : Ordered p) :
    ∃ v : Book → Nat, ∀ x y, ranked p x y → v y < v x :=
  ⟨_,extend (ranked_anti ok) (safe p ok)⟩

def reversedDissent : Ballot := scored fun i s =>
  match i,s with
  | false,first | true,neither => 2
  | _,second => 1
  | _,_ => 0

theorem reversed :
    Ordered reversedDissent ∧ Modest (reversedDissent false) first second ∧
    reversedDissent false first neither ∧ reversedDissent true neither second ∧
    ¬ Respected reversedDissent false first neither ∧
    ¬ Respected reversedDissent true second neither ∧ Chooses (join reversedDissent) := by
  have ok : Ordered reversedDissent := admissible _
  have m : Modest (reversedDissent false) first second := by simp [Modest,reversedDissent,scored]
  refine ⟨ok,m,?_,?_,?_,?_,one_reader ok (.inl m)⟩ <;>
    simp [Respected,reversedDissent,scored,Bool.forall_bool]

inductive Option4 where
  | a | b | c | d
  deriving DecidableEq
open Option4

def four : Profile Bool Option4 := scored fun i x =>
  match i,x with
  | false,d | true,b => 3
  | false,a | true,c => 2
  | false,b | true,d => 1
  | _,_ => 0

def rights (x y : Option4) : Prop :=
  (x = a ∧ y = b ∧ four false x y) ∨ (x = c ∧ y = d ∧ four true x y)

theorem disjoint :
    Ordered four ∧ Strict rights ∧ rights a b ∧ rights c d ∧
    ¬ rights b c ∧ ¬ rights c b ∧ ¬ rights a d ∧ ¬ rights d a ∧
    AllPrefer four b c ∧ AllPrefer four d a := by
  have ok : Ordered four := admissible _
  have closedR : Strict rights := by
    constructor
    · intro x
      unfold rights
      grind
    intro x y z
    unfold rights
    grind
  refine ⟨ok,closedR,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [rights,AllPrefer,Bool.forall_bool,four,scored]

theorem simultaneous : ¬ Chooses (combine rights four) := by
  apply cycle (a := a) (b := b) (c := c) (d := d) <;>
    simp [combine,rights,AllPrefer,Bool.forall_bool,four,scored]

-- Simultaneous inclusion differs from adding b>c or d>a first.
def priorBC (x : Option4) : Nat := match x with
  | a => 3 | b => 2 | c => 1 | d => 0
def priorDA (x : Option4) : Nat := match x with
  | c => 3 | d => 2 | a => 1 | b => 0

theorem sequential :
    (∀ x y, rights x y → priorBC y < priorBC x ∧ priorDA y < priorDA x) ∧
    priorBC c < priorBC b ∧ priorBC d < priorBC a ∧
    priorDA a < priorDA d ∧ priorDA b < priorDA c ∧
    ¬ ∃ v : Option4 → Nat, ∀ x y, combine rights four x y → v y < v x := by
  refine ⟨?_,by decide,by decide,by decide,by decide,?_⟩
  · rintro x y (⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩) <;> decide
  rintro ⟨v,h⟩
  have ab := h a b (by simp [combine,rights,four,scored])
  have cd := h c d (by simp [combine,rights,four,scored])
  have bc := h b c (by simp [combine,rights,AllPrefer,Bool.forall_bool,four,scored])
  have da := h d a (by simp [combine,rights,AllPrefer,Bool.forall_bool,four,scored])
  omega

def bothRefuse : Ballot := fun _ => align false

theorem hold_rights :
    Ordered bothRefuse ∧ (∀ x y, priority bothRefuse x y ↔ priority align x y) ∧
    ¬ ranked align first second ∧ ranked bothRefuse first second ∧
    Modest (bothRefuse true) second first ∧ Chooses (join bothRefuse) := by
  have ok : Ordered bothRefuse := fun _ => (show Ordered align from admissible _) false
  have m : Modest (bothRefuse true) second first := by simp [Modest,bothRefuse,align,scored]
  refine ⟨ok,?_,?_,?_,m,one_reader ok (.inr m)⟩
  · intro x y
    cases x <;> cases y <;> simp [priority,bothRefuse,align,scored]
  all_goals simp [ranked,combine,priority,AllPrefer,Bool.forall_bool,bothRefuse,align,scored]

-- If the motive changes without changing the ranking, no ranking rule
-- can admit even this single comparison on grounds of its new rationale.
theorem reconsider {f : Policy} (powers : Both f) (s : Social f) :
    ¬ f readers first second := by
  intro h
  have ok : Ordered readers := admissible _
  exact cycle (powers.1.2.2 _ ok (Nat.lt_succ_self 1))
    (powers.2.2.1 _ ok (Nat.lt_succ_self 0)) (fun _ => h)
    (fun e => (e rfl).elim) (s _ ok)
end Exchange

end Philosophy.Arguments.ParetianLiberal
end
