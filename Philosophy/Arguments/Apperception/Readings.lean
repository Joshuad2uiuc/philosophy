module

public import Philosophy.Arguments.Apperception.Reconstruction

/-!
# Kant — Unity of apperception

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Apperception

/-!
## Alternative premises

Can successive recipients share contents while only the final recipient can combine everything?
-/

namespace Alternatives
open Reconstruction
variable {n : Nat}
abbrev Stage (n : Nat) := Fin (n+2)
def last (n : Nat) : Stage n := ⟨n+1, by omega⟩
def prior (n : Nat) : Stage n := ⟨n, by omega⟩
def delivered (k : Nat) : Access (Stage n) Nat (Stage n) :=
  fun s e x => x.val ≤ s.val + k ∧ x.val ≤ e

theorem threshold (k : Nat) (s : Stage n) :
    (Joint (delivered k) s ↔ n+1 ≤ s.val + k) ∧
    (SameSubject (delivered k) s ↔ n+1 ≤ s.val + k) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨e,h⟩
    exact (h (last n)).1
  · exact fun h => ⟨n+1, fun x => by unfold delivered; omega⟩
  · intro h
    obtain ⟨e, seen⟩ := h (last n)
    exact seen.1
  · exact fun h x => ⟨n+1, by unfold delivered; omega⟩

theorem common_data (k n : Nat) :
    Fuse (delivered (n := n) k) ∧ ¬ Exclusive (delivered (n := n) k) ∧
    ∀ x y : Stage n, Linked (delivered k) x y := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun s e f => ⟨max e f, fun x h => by unfold delivered at *; omega⟩
  · intro own
    have eq := own (prior n) (prior n) (last n)
      ⟨n, by simp [delivered, prior]⟩ ⟨n, by simp [delivered, prior, last]; omega⟩
    have bad := congrArg Fin.val eq
    simp [prior, last] at bad
  · exact fun x y => ⟨last n, n+1, by unfold delivered last; simp; omega⟩

theorem unique_final (n k : Nat) :
    (Joint (delivered k) (last n) ∧
      ∀ t, SameSubject (delivered k) t → t = last n) ↔ k = 0 := by
  constructor
  · rintro ⟨_, sole⟩
    by_cases zero : k = 0
    · exact zero
    have eq := sole (prior n) ((threshold k _).2.mpr (by simp [prior]; omega))
    have bad := congrArg Fin.val eq
    simp [prior, last] at bad
  · rintro rfl
    refine ⟨(threshold 0 _).1.mpr (by simp [last]), fun t ht => ?_⟩
    have h := (threshold 0 _).2.mp ht
    apply Fin.ext
    simp [last]
    omega

theorem duplicate (n : Nat) :
    prior n ≠ last n ∧ Joint (delivered 1) (prior n) ∧
    (∀ e x, delivered 1 (prior n) e x ↔ delivered 1 (last n) e x) ∧
    (∀ e x, delivered 0 (last n) e x ↔ delivered 1 (last n) e x) := by
  refine ⟨fun h => ?_, (threshold 1 _).1.mpr (by simp [prior]), ?_, ?_⟩
  · have bad := congrArg Fin.val h
    simp [prior, last] at bad
  all_goals intro e x; simp [delivered, prior, last]; omega

end Alternatives

/-!
## Boundary case

Can a faithful report make two private occurrences jointly accessible?
-/

namespace Boundary
open Reconstruction
variable {S E X Y : Type} (m : Access S E X) (f : X → Y)

def contents : Access S E Y := fun s e y => ∃ x, m s e x ∧ f x = y
def exchange (s : S) := ∀ x y, f x = f y → Can m s x → Can m s y

theorem faithful (s : S) (unique : ∀ x y, f x = f y → x = y)
    (joint : Joint (contents m f) s) : Joint m s := by
  obtain ⟨e,h⟩ := joint
  refine ⟨e,?_⟩
  intro x
  obtain ⟨y,a,b⟩ := h (f x)
  exact unique _ _ b ▸ a

abbrev Token := Bool × Bool
def fork : Access Bool Unit Token := fun s _ x => x.1 = s

theorem reports :
    Exclusive fork ∧ Fuse fork ∧
    (∀ s, Joint (contents fork Prod.snd) s) ∧
    (∀ s, ¬ exchange fork Prod.snd s) ∧
    ¬ ∃ s e, fork s e (true,true) ∧ fork s e (false,false) := by
  refine ⟨?_,fun _ _ _ => ⟨(),fun _ h => h.elim id id⟩,
    fun s => ⟨(),fun y => ⟨(s,y),rfl,rfl⟩⟩,?_,?_⟩
  · rintro _ _ _ ⟨_,a⟩ ⟨_,b⟩
    exact a.symm.trans b
  · intro s h
    obtain ⟨_,e⟩ := h (s,s) (!s,s) rfl ⟨(),rfl⟩
    change (!s) = s at e
    cases s <;> cases e
  · rintro ⟨_,_,a,b⟩
    exact Bool.noConfusion (a.trans b.symm)

theorem repair (s : S) (finite : ∃ xs : List X, ∀ x, x ∈ xs)
    (fuse : Fuse m) (h : Joint (contents m f) s) :
    Joint m s ↔ exchange m f s := by
  constructor
  · rintro ⟨e,all⟩ _ y _ _
    exact ⟨e,all y⟩
  · intro swap
    obtain ⟨seed,cover⟩ := h
    obtain ⟨e,all⟩ := (fusion_iff m finite seed).mp fuse s
    refine ⟨e,fun x => all x ?_⟩
    obtain ⟨y,a,b⟩ := cover (f x)
    exact swap _ _ b ⟨seed,a⟩

def oneAtTime : Access Unit Bool Bool := fun _ e x => x = e
def twoAtOnce : Access Unit Bool Bool := fun _ _ _ => True

theorem controls :
    Joint (contents oneAtTime (fun _ => ())) () ∧ exchange oneAtTime (fun _ => ()) () ∧
    ¬ Joint oneAtTime () ∧ Fuse twoAtOnce ∧
    Joint twoAtOnce () ∧ ¬ (∀ x y : Bool, (() : Unit) = () → x = y) := by
  refine ⟨⟨true,fun _ => ⟨true,rfl,rfl⟩⟩,fun _ y _ _ => ⟨y,rfl⟩,?_,
    fun _ _ _ => ⟨true,fun _ _ => True.intro⟩,⟨true,fun _ => True.intro⟩,?_⟩
  · rintro ⟨e,h⟩
    exact Bool.noConfusion ((h true).trans (h false).symm)
  · exact fun h => Bool.noConfusion (h false true rfl)
theorem disconnected : ¬ Connected (Linked fork) := by
  intro net
  obtain ⟨s,h,_⟩ := common_perspective fork reports.1
    (fun x => ⟨x.1,(),rfl⟩) net
  obtain ⟨_,a⟩ := h (true,true)
  obtain ⟨_,b⟩ := h (false,false)
  exact reports.2.2.2.2 ⟨s,(),a,b⟩

theorem missing : ¬ Fuse oneAtTime := by
  intro h
  obtain ⟨e,k⟩ := h () true false
  exact controls.2.2.1 ⟨e,fun x => k x (by cases x <;> simp [oneAtTime])⟩

end Boundary

/-!
## Related arguments

Does being able to combine the units of a count suffice for recognizing their combination as
one’s own?
-/

namespace Exchange
open Reconstruction

variable {S E X : Type}
-- Each position denotes a unit of a proposed count. An alternative records
-- whether it entered by the subject's successive addition at that position.
abbrev History (X : Type) := X → Bool
def proper (h : History X) := ∀ x, h x = true
def certified (m v : Access S E X) : Access S E X :=
  fun s e x => m s e x ∧ v s e x
def recognizes (m v : Access S E X) (s : S) (e : E) :=
  ∀ h : History X, (∀ x, certified m v s e x → h x = true) → proper h

theorem count (m v : Access S E X) (s : S) (e : E) :
    recognizes m v s e ↔ ∀ x, certified m v s e x := by
  classical
  constructor
  · intro k x
    let h : History X := fun y => decide (certified m v s e y)
    have ok := k h (fun y p => decide_eq_true p) x
    exact of_decide_eq_true ok
  · exact fun cover h matchObs x => matchObs x (cover x)

theorem combine (m v : Access S E X) (finite : ∃ xs : List X, ∀ x, x ∈ xs)
    (own : Exclusive m) (available : ∀ x, ∃ s, Can (certified m v) s x)
    (net : Connected (Linked m)) (merge : Fuse (certified m v)) :
    ∃ s, (∃ e, recognizes m v s e) ∧ Joint m s ∧ ∀ t, SameSubject m t → t = s := by
  have seen : ∀ x, ∃ s, Can m s x := by
    intro x
    obtain ⟨s,e,h,_⟩ := available x
    exact ⟨s,e,h⟩
  obtain ⟨s,all,one⟩ := common_perspective m own seen net
  have strong : SameSubject (certified m v) s := by
    intro x
    obtain ⟨t,e,h⟩ := available x
    have eq := own x t s ⟨e,h.1⟩ (all x)
    exact ⟨e,eq ▸ h⟩
  obtain ⟨a,_⟩ := net
  obtain ⟨seed,_⟩ := strong a
  obtain ⟨e,h⟩ := (fusion_iff _ finite seed).mp merge s
  exact ⟨s,⟨e,(count _ _ _ _).mpr (fun x => h x (strong x))⟩,
    ⟨e,fun x => (h x (strong x)).1⟩,one⟩

abbrev Three := Fin 3
def visible : Access Unit Three Three := fun _ _ _ => True
def two : Access Unit Three Three := fun _ e x => x ≠ e

theorem bare_acts :
    Exclusive visible ∧ Connected (Linked visible) ∧ Fuse visible ∧ Joint visible () := by
  refine ⟨fun _ _ _ _ _ => rfl,⟨0,fun _ => .link ⟨(),0,trivial,trivial⟩⟩,
    fun _ _ _ => ⟨0,fun _ _ => trivial⟩,?_⟩
  obtain ⟨s,h,_⟩ := finite_unity visible ⟨[0,1,2],by decide⟩
    (fun _ _ _ _ _ => rfl) (fun _ => ⟨(),0,trivial⟩)
    ⟨0,fun _ => .link ⟨(),0,trivial,trivial⟩⟩ (fun _ _ _ => ⟨0,fun _ _ => trivial⟩)
  exact h

theorem pairwise :
    (∀ x y, Linked (certified visible two) x y) ∧
    ¬(∃ e, recognizes visible two () e) ∧ ¬Fuse (certified visible two) := by
  have pairs : ∀ x y, ∃ e : Three, x ≠ e ∧ y ≠ e := by decide
  have no : ¬(∃ e, recognizes visible two () e) := by
    rintro ⟨e,k⟩
    exact ((count _ _ _ _).mp k e).2 rfl
  refine ⟨?_,no,?_⟩
  · intro x y
    obtain ⟨e,a,b⟩ := pairs x y
    exact ⟨(),e,⟨trivial,a⟩,trivial,b⟩
  intro merge
  have avail : ∀ x, ∃ s, Can (certified visible two) s x := by
    intro x
    obtain ⟨e,a,_⟩ := pairs x x
    exact ⟨(),e,trivial,a⟩
  obtain ⟨_,k,_⟩ := combine visible two ⟨[0,1,2],by decide⟩ bare_acts.1 avail bare_acts.2.1 merge
  exact no k

theorem positive :
    (∃ e, recognizes visible visible () e) ∧
    SameSubject (certified visible two) () ∧
    ¬(∃ e, recognizes visible two () e) := by
  refine ⟨⟨0,(count _ _ _ _).mpr (fun _ => ⟨trivial,trivial⟩)⟩,?_,pairwise.2.1⟩
  intro x
  obtain ⟨_,e,p,_⟩ := pairwise.1 x x
  exact ⟨e,p⟩

-- A list starts with the most recent operation. A false position receives
-- the correct running total from outside. The displayed number stays right.
def display : List Bool → Nat
  | [] => 0
  | true::xs => display xs + 1
  | false::xs => xs.length + 1
def work : List Bool → Nat
  | [] => 0
  | true::xs => work xs + 1
  | false::xs => work xs

theorem numerical (xs : List Bool) :
    display xs = xs.length ∧ work xs ≤ xs.length ∧
    (work xs = display xs ↔ ∀ b ∈ xs, b = true) := by
  induction xs with
  | nil => simp [display,work]
  | cons x xs ih =>
    rcases ih with ⟨d,b,p⟩
    rw [d] at p
    cases x
    · have ne : work xs ≠ xs.length + 1 := by omega
      simp [display,work,ne, Nat.le_succ_of_le b]
    · simp [display,work,d,b,p]

def steps (h : History Three) : List Bool := [h 2,h 1,h 0]
def perfect : History Three := fun _ => true
def receipt : History Three := fun i => decide (i = 2)
def firstMissing : History Three := fun i => decide (i ≠ 0)
def next (h : History Three) (n : Nat) := display (steps h) + n

theorem summary (h : History Three) :
    (work (steps h) = display (steps h) ↔ proper h) ∧
    (∀ n, next h n = next perfect n) := by
  refine ⟨?_,?_⟩
  · rw [(numerical _).2.2]
    constructor
    · intro k x
      have mem : x ∈ ([0,1,2] : List Three) :=
        (show ∀ z : Three, z ∈ ([0,1,2] : List Three) by decide) x
      simp at mem
      rcases mem with rfl|rfl|rfl <;> apply k <;> simp [steps]
    intro k b m
    simp [steps] at m
    rcases m with rfl|rfl|rfl <;> apply k
  intro n
  unfold next
  rw [(numerical _).1,(numerical _).1]
  rfl

theorem compressed :
    work (steps firstMissing) = work (steps (fun i => decide (i ≠ 1))) ∧
    firstMissing 0 ≠ decide ((0 : Three) ≠ 1) ∧
    ¬proper receipt ∧ (∀ n, next receipt n = next perfect n) ∧
    (∀ h, work (steps h) = work (steps perfect) → proper h) := by
  refine ⟨rfl,by decide,fun k => Bool.false_ne_true (k 0),(summary _).2,?_⟩
  intro h e
  apply (summary _).1.mp
  rw [e,(numerical _).1]
  rfl

structure Chain where
  deeds : History Three
  memory : History Three
  bearer : Three → Bool

def score (x : Chain) := work (steps x.memory)
def sound (x : Chain) := score x ≤ work (steps x.deeds)
def persists (x : Chain) := ∀ i, x.bearer i = x.bearer 2

def single : Chain := ⟨perfect,perfect,fun _ => true⟩
def succession : Chain := ⟨perfect,perfect,fun i => decide (i = 2)⟩
def copy : Chain := ⟨receipt,perfect,fun _ => true⟩
def misplaced : Chain := ⟨firstMissing,fun i => decide (i ≠ 1),fun _ => true⟩

theorem copying :
    copy.memory = single.memory ∧ score copy = score single ∧
    copy.deeds 2 = true ∧ ¬proper copy.deeds ∧ ¬sound copy ∧
    sound misplaced ∧ misplaced.deeds ≠ misplaced.memory := by
  refine ⟨rfl,rfl,rfl,compressed.2.2.1,?_,?_,?_⟩
  · change ¬3 ≤ 1; decide
  · change 2 ≤ 2; decide
  exact fun h => compressed.2.1 (congrFun h 0)

theorem economical (x : Chain) (trust : sound x) (matchTotal : score x = score single) :
    proper x.deeds := by
  apply compressed.2.2.2.2
  have bound := (numerical (steps x.deeds)).2.1
  change work (steps x.deeds) ≤ 3 at bound
  unfold sound at trust
  rw [matchTotal] at trust
  exact Nat.le_antisymm bound trust

theorem handoff :
    single.memory = succession.memory ∧ single.deeds = succession.deeds ∧
    single.bearer 2 = succession.bearer 2 ∧ sound single ∧ sound succession ∧
    proper succession.deeds ∧ persists single ∧ ¬persists succession ∧
    (∃ e, recognizes visible visible () e) := by
  exact ⟨rfl,rfl,rfl,Nat.le_refl _,Nat.le_refl _,
    economical _ (Nat.le_refl _) rfl,fun _ => rfl,
    fun h => Bool.false_ne_true (h 0),positive.1⟩

def continuous (h : History Three) :=
  (h 2 = true → h 1 = true) ∧ (h 1 = true → h 0 = true)
def sufficient (D : History Three → Prop) (i : Three) :=
  ∀ h, D h → h i = true → proper h

theorem positions :
    continuous perfect ∧ sufficient continuous 2 ∧
    ¬sufficient continuous 1 ∧ ¬sufficient (fun _ => True) 2 ∧
    ¬sufficient (fun _ => True) 1 := by
  have middle : ¬sufficient continuous 1 := by
    intro k
    let h : History Three := fun i => decide (i ≠ 2)
    have p : continuous h := ⟨fun _ => rfl,fun _ => rfl⟩
    exact Bool.false_ne_true (k h p rfl 2)
  refine ⟨⟨id,id⟩,?_,middle,fun k => compressed.2.2.1 (k receipt trivial rfl),
    fun k => middle (fun h _ => k h trivial)⟩
  intro h c last i
  have prev := c.1 last
  have mem := (show ∀ z : Three, z ∈ ([0,1,2] : List Three) by decide) i
  simp at mem
  rcases mem with rfl|rfl|rfl
  · exact c.2 prev
  · exact prev
  exact last

-- The same record judged first as a record of the count, then as a record
-- of which additions were performed by the present bearer.
def personal (x : Chain) (i : Three) :=
  x.deeds i && decide (x.bearer i = x.bearer 2)
def mark (x : Chain) : Access Unit Three Three := fun _ _ i => x.memory i = true
def reliableFor (x : Chain) (history : History Three) :=
  ∀ i, x.memory i = true → history i = true

theorem transfer (x : Chain) (h : reliableFor x x.deeds) :
    (∃ e, recognizes visible (mark x) () e) → proper x.deeds := by
  rintro ⟨e,k⟩
  exact k x.deeds (fun i p => h i p.2)

theorem acknowledged :
    (∃ e, recognizes visible (mark single) () e) ∧
    (∃ e, recognizes visible (mark succession) () e) ∧
    reliableFor succession succession.deeds ∧
    ¬reliableFor succession (personal succession) ∧
    score succession = score single ∧ work (steps (personal succession)) = 1 ∧
    ¬proper (personal succession) ∧ proper (personal single) ∧
    (∃ e, recognizes visible (mark copy) () e) ∧ ¬reliableFor copy copy.deeds := by
  have k (x : Chain) (h : x.memory = perfect) :
      ∃ e, recognizes visible (mark x) () e := by
    refine ⟨0,(count _ _ _ _).mpr ?_⟩
    exact fun i => ⟨trivial,congrFun h i⟩
  exact ⟨k _ rfl,k _ rfl,fun _ => id,fun h => Bool.false_ne_true (h 0 rfl),
    rfl,rfl,fun h => Bool.false_ne_true (h 0),fun _ => rfl,
    k _ rfl,fun h => copying.2.2.2.1 (transfer _ h (k _ rfl))⟩

end Exchange

end Philosophy.Arguments.Apperception
end
