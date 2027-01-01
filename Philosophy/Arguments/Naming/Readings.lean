module

public import Philosophy.Arguments.Naming.Reconstruction

/-!
# Kripke — Names and descriptions

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Naming

/-!
## Alternative premises

Does distinguishing each person locally let modal tests detect a change of teacher?
-/

namespace Alternatives
open Reconstruction
def visible {D : Type} : Context D → Prop
  | .same _ => False
  | .deny p | .box p => visible p
  | .both p q => visible p ∧ visible q
  | _ => True

abbrev World := Option Bool
def R : Frame World := fun _ _ => True
def lives : Term World Bool := fun _ _ => True
def role : Term World Bool := fun w x => x = w.isNone
def anchor := name lives true
def moving := description role
def swap : World → World
  | none => none
  | some v => some (!v)
def sees : Nat → Term World Bool := fun _ w x => x = w.getD true
def blank : Nat → Term World Bool := fun _ _ _ => True
def tracks : Nat → Term World Bool := fun _ _ x => x = true

theorem control (P : Nat → Term World Bool) :
    ¬ Equivalent R lives P none anchor moving ∧
    Equivalent R lives P none anchor (actualized lives role none) := by
  exact ⟨role_change R lives P (.next .here trivial) (show sole role (some true) false from
    ⟨rfl, fun _ => id⟩) Bool.false_ne_true, rigidified R lives P ⟨rfl, fun _ => id⟩ _⟩

theorem transport (P : Nat → Term World Bool)
    (matchP : ∀ k w, P k w true ↔ P k (swap w) (swap w).isNone)
    (p : Context Bool) (ok : visible p) (w : World) :
    holds R lives P anchor w p ↔ holds R lives P moving (swap w) p := by
  induction p generalizing w with
  | existsAt _ => exact Iff.rfl
  | same _ => exact False.elim ok
  | defined => exact ⟨fun _ => ⟨_, rfl, fun _ => id⟩, fun _ => ⟨true, trivial, rfl⟩⟩
  | has k =>
    constructor
    · rintro ⟨x, ⟨_, rfl⟩, hx⟩
      exact ⟨_, ⟨rfl, fun _ => id⟩, (matchP k w).mp hx⟩
    · rintro ⟨x, hx, hp⟩
      have eq : x = (swap w).isNone := hx.1
      exact ⟨true, ⟨trivial, rfl⟩, (matchP k w).mpr (eq ▸ hp)⟩
  | deny _ ih => exact not_congr (ih ok w)
  | both _ _ ih kh => exact and_congr (ih ok.1 w) (kh ok.2 w)
  | box q ih =>
    constructor
    · intro h v _
      have ss : swap (swap v) = v := by cases v with
        | none => rfl
        | some b => cases b <;> rfl
      exact ss ▸ (ih ok (swap v)).mp (h (swap v) trivial)
    · exact fun h v _ => (ih ok v).mpr (h (swap v) trivial)

theorem hidden (p : Context Bool) (ok : visible p) :
    (holds R lives blank anchor none p ↔ holds R lives blank moving none p) ∧
    (holds R lives sees anchor none p ↔ holds R lives sees moving none p) :=
  ⟨transport blank (fun _ _ => Iff.rfl) p ok none,
   transport sees (by
      intro k w
      cases w with
      | none => exact Iff.rfl
      | some b => cases b <;> simp [sees, swap]) p ok none⟩

theorem separates :
    (∀ w, ¬ (sees 0 w true ↔ sees 0 w false)) ∧
    visible (D := Bool) (.box (.has 0)) ∧
    holds R lives tracks anchor none (.box (.has 0)) ∧
    ¬ holds R lives tracks moving none (.box (.has 0)) := by
  refine ⟨?_, trivial, fun _ _ => ⟨true, ⟨trivial, rfl⟩, rfl⟩, ?_⟩
  · intro w h
    exact (Ne.symm Bool.false_ne_true) (by
      cases w with
      | none => exact (h.mp rfl).symm
      | some b => cases b with
        | true => exact (h.mp rfl).symm
        | false => exact h.mpr rfl)
  · intro h
    obtain ⟨x, hx, e⟩ := h (some false) trivial
    exact Bool.false_ne_true ((show x = false from hx.1).symm.trans e)

end Alternatives

/-!
## Boundary case

Can two rigid expressions still pick out different people after a name has been passed on?
-/

namespace Boundary
open Reconstruction Reconstruction.Person
variable {W D : Type}

-- Each link borrows a use or starts a new convention with a chosen anchor.
def source (c : W) : List (Option W) → W
  | [] => c
  | none :: rest => source c rest
  | some d :: rest => source d rest

theorem copy (c : W) (n : Nat) :
    source c (List.replicate n none) = c := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem reanchor (c d : W) (links : List (Option W)) (n : Nat) :
    source c (links ++ some d :: List.replicate n none) = d := by
  induction links generalizing c with
  | nil => exact copy d n
  | cons x xs ih =>
    cases x with
    | none => exact ih c
    | some k => exact ih k

theorem listener (R : Frame W) (alive role : Term W D) (P : Nat → Term W D)
    (c w : W) (chain : List (Option W)) (a : D)
    (birth : sole role (source c chain) a) (here : alive w a) :
    Equivalent R alive P w (actualized alive role (source c chain))
      (actualized alive role w) ↔ sole role w a := by
  rw [fixing alive birth]
  exact ⟨fun eq => ((eq (.same a)).mp ⟨here,rfl⟩).2,fun h => rigidified R alive P h w⟩

theorem contrast (n : Nat) :
    let use := fun d => actualized present teacher d
    (¬Equivalent allWorlds present teaches false
      (use (source true (List.replicate n none))) (use false)) ∧
    Equivalent allWorlds present teaches false
      (use (source true (some false :: List.replicate n none))) (use false) := by
  simp only [source,copy]
  rw [fixing present (one_teacher true)]
  exact ⟨changed_anchor.1,fun _ => Iff.rfl⟩

-- true as a context means the public claimant wrote the proof.
-- true as a person is Gödel, false as a person is Schmidt.
def existsHere : Term Bool Bool := fun _ _ => True
def author : Term Bool Bool := fun w x => x = w
def claimant : Term Bool Bool := fun _ x => x = true
def tests : Nat → Term Bool Bool := fun _ => author
def utter (newUse c : Bool) := name existsHere (if newUse then c else true)

theorem identifies (c a : Bool) (role : Term Bool Bool) (h : sole role c a)
    (fresh : Bool) :
    Equivalent allWorlds existsHere tests c (utter fresh c)
      (actualized existsHere role c) ↔ (if fresh then c else true) = a := by
  rw [fixing existsHere h]
  constructor
  · intro eq
    exact ((eq (.same (if fresh then c else true))).mp ⟨trivial,rfl⟩).2
  · intro same
    unfold utter
    rw [same]
    exact fun _ => Iff.rfl

theorem testimony (c fresh : Bool) :
    (Equivalent allWorlds existsHere tests c (utter fresh c)
      (actualized existsHere author c) ↔ fresh = true ∨ c = true) ∧
    (Equivalent allWorlds existsHere tests c (utter fresh c)
      (actualized existsHere claimant c) ↔ fresh = false ∨ c = true) := by
  rw [identifies c c author ⟨rfl,fun _ h => h⟩,
      identifies c true claimant ⟨rfl,fun _ h => h⟩]
  cases fresh <;> cases c <;> simp

theorem wrong_but_rigid :
    (∀ w, utter false false w true ∧ actualized existsHere author false w false) ∧
    ¬Equivalent allWorlds existsHere tests false (utter false false)
      (actualized existsHere author false) ∧
    Equivalent allWorlds existsHere tests false (utter false false)
      (actualized existsHere claimant false) := by
  refine ⟨fun _ => ⟨⟨trivial,rfl⟩,trivial,rfl,fun _ h => h⟩,?_,?_⟩
  · rw [(testimony false false).1]
    decide
  · exact (testimony false false).2.mpr (.inl rfl)

end Boundary

/-!
## Related arguments

Can a descriptive cluster survive Aristotle’s possible loss of every achievement?
-/

namespace Exchange
open Reconstruction
variable {W D K : Type}
abbrev Rule (K : Type) := (K → Prop) → Prop
abbrev Clues (W D K : Type) := W → D → K → Prop
def includes (s t : K → Prop) := ∀ k, s k → t k
def admissible (Q : Rule K) :=
  (∀ s t, includes s t → Q s → Q t) ∧ ¬ Q (fun _ => False)
def role (p : Clues W D K) (Q : Rule K) : Term W D := fun v x => Q (p v x)
def present (_ : W) (_ : D) := True
variable (R : Frame W) (P : Nat → Term W D) (w : W) (a : D) (p : Clues W D K)
def tracks (Q : Rule K) :=
  Equivalent R present P w (name present a) (description (role p Q))
theorem criterion (Q : Rule K) :
    tracks R P w a p Q ↔ ∀ v, Path R w v → sole (role p Q) v a := by
  unfold tracks
  rw [modal_criterion R present P (description_single _)]
  constructor
  · intro h v b
    exact (h v b a).mp ⟨trivial,rfl⟩
  · intro h v b x
    constructor
    · rintro ⟨_,rfl⟩
      exact h v b
    · intro hx
      exact ⟨trivial,(h v b).2 _ hx.1⟩

def separates :=
  (∀ v, Path R w v → ∃ k, p v a k) ∧
  ∀ u v y, Path R w u → Path R w v → y ≠ a → ¬ includes (p u a) (p v y)
def generated : Rule K :=
  fun s => ∃ u, Path R w u ∧ includes (p u a) s

theorem fixed_rule :
    (∃ Q, admissible Q ∧ tracks R P w a p Q) ↔ separates R w a p := by
  classical
  constructor
  · rintro ⟨Q,⟨mon,zero⟩,h⟩
    have s := (criterion _ _ _ _ _ _).mp h
    constructor
    · intro v b
      apply Classical.byContradiction
      intro e
      exact zero (mon _ _ (fun k hk => e ⟨k,hk⟩) (s v b).1)
    intro u v y bu bv ne inc
    exact ne ((s v bv).2 y (mon _ _ inc (s u bu).1))
  · rintro ⟨live,sep⟩
    refine ⟨generated R w a p,⟨?_,?_⟩,(criterion _ _ _ _ _ _).mpr ?_⟩
    · rintro s t sub ⟨v,b,h⟩
      exact ⟨v,b,fun i x => sub i (h i x)⟩
    · rintro ⟨v,b,h⟩
      obtain ⟨k,x⟩ := live v b
      exact h k x
    intro v b
    refine ⟨⟨v,b,fun _ => id⟩,?_⟩
    rintro y ⟨u,d,h⟩
    exact Classical.byContradiction (fun ne => sep u v y d b ne h)
def necessary (Q : Rule K) := ∀ v, Path R w v → Q (p v a)
def one : Rule K := fun s => ∃ k, s k
theorem modest :
    (∃ Q, admissible Q ∧ necessary R w a p Q) ↔
    ∀ v, Path R w v → ∃ k, p v a k := by
  constructor
  · rintro ⟨Q,⟨mon,empty⟩,h⟩ v b
    apply Classical.byContradiction
    intro zero
    exact empty (mon _ _ (fun k e => zero ⟨k,e⟩) (h v b))
  intro h
  refine ⟨one,⟨?_,?_⟩,h⟩
  · rintro s t sub ⟨k,e⟩
    exact ⟨k,sub k e⟩
  · rintro ⟨k,e⟩
    exact e

def free (_ _ : Bool) := True
theorem start : Path free false true := .next .here trivial
def changes (v x k : Bool) := x = true ∧ k = v
def rotates (v x k : Bool) := k = (if x then v else !v)
def infant (v x k : Bool) := v = false ∧ x = true ∧ k = true
variable (A : Nat → Term Bool Bool)
theorem each_lost :
    (∀ k, ∃ v, Path free false v ∧ ¬changes v true k) ∧
    tracks free A false true changes one := by
  constructor
  · intro k
    exact ⟨!k,.next .here trivial,fun h => by cases k <;> cases h.2⟩
  apply (criterion _ _ _ _ _ _).mpr
  exact fun v _ => ⟨⟨v,rfl,rfl⟩,fun _ h => by obtain ⟨_,e,_⟩ := h; exact e⟩

theorem across :
    (∃ Q, admissible Q ∧ necessary free false true rotates Q) ∧
    (∀ v, ∃ Q, admissible Q ∧ sole (role rotates Q) v true) ∧
    ¬ ∃ Q, admissible Q ∧ tracks free A false true rotates Q := by
  refine ⟨(modest _ _ _ _).mpr (fun v _ => ⟨v,rfl⟩),?_,?_⟩
  · intro v
    refine ⟨fun s => s v,⟨fun _ _ sub => sub v,id⟩,rfl,?_⟩
    intro y h
    change v = (if y then v else !v) at h
    cases y <;> cases v <;> first | rfl | cases h
  · intro h
    exact ((fixed_rule _ _ _ _ _).mp h).2 false true false .here start
      (by decide) (fun _ => id)
theorem jointly :
    ¬(∃ Q, admissible Q ∧ necessary free false true infant Q) ∧
    ¬(∃ Q, admissible Q ∧ tracks free A false true infant Q) ∧
    Equivalent free present A false (name present true)
      (actualized present (role infant one) false) := by
  have bad : ¬∀ v, Path free false v → ∃ k, infant v true k := by
    intro h
    obtain ⟨_,e,_⟩ := h _ start
    cases e
  refine ⟨fun h => bad ((modest _ _ _ _).mp h),
    fun h => bad ((fixed_rule _ _ _ _ _).mp h).1,?_⟩
  apply rigidified
  exact ⟨⟨true,rfl,rfl,rfl⟩,fun _ h => by obtain ⟨_,_,e,_⟩ := h; exact e⟩

def grows (v x k : Bool) :=
  (k = false ∧ (x = true ∨ v = true)) ∨ (k = true ∧ x = true ∧ v = true)
theorem superior :
    (∀ v, includes (grows v false) (grows v true) ∧ ¬includes (grows v true) (grows v false)) ∧
    ¬ ∃ Q, admissible Q ∧ tracks free A false true grows Q := by
  constructor
  · intro v
    constructor
    · intro k
      simp [grows]
      grind
    · intro inc
      cases v
      · have h := inc false (.inl ⟨rfl,.inl rfl⟩)
        simp [grows] at h
      · have h := inc true (.inr ⟨rfl,rfl,rfl⟩)
        simp [grows] at h
  intro h
  apply ((fixed_rule _ _ _ _ _).mp h).2 false true false .here start (by decide)
  intro k
  simp [grows]

def origins (share : Bool) (v x k : Bool) :=
  infant v x k ∨ k = false ∧ (x = true ∨ share = true)
theorem birth :
    tracks free A false true (origins false) one ∧
    necessary free false true (origins true) one ∧
    ¬ ∃ Q, admissible Q ∧ tracks free A false true (origins true) Q := by
  refine ⟨(criterion _ _ _ _ _ _).mpr ?_,
    fun _ _ => ⟨false,.inr ⟨rfl,.inl rfl⟩⟩,?_⟩
  · intro v _
    refine ⟨⟨false,.inr ⟨rfl,.inl rfl⟩⟩,?_⟩
    rintro y ⟨k,(_|_)⟩ <;> (try unfold infant at *) <;> grind
  intro h
  apply ((fixed_rule _ _ _ _ _).mp h).2 true true false start start (by decide)
  intro k
  simp [origins,infant]

def situated (v : Bool) : Rule Bool := fun s => s v
theorem context_change :
    (∀ v, Equivalent free present A false (name present true)
      (actualized present (role rotates (situated v)) v)) ∧
    ¬(∃ Q, ∀ v, Equivalent free present A false (name present true)
      (actualized present (role rotates Q) v)) := by
  constructor
  · intro v
    apply rigidified
    refine ⟨rfl,?_⟩
    intro y h
    change v = (if y then v else !v) at h
    cases v <;> cases y <;> first | rfl | cases h
  rintro ⟨Q,h⟩
  have s : ∀ v, sole (role rotates Q) v true := by
    intro v
    exact ((h v (.same true)).mp ⟨trivial,rfl⟩).2
  have conflict : rotates true false = rotates false true := rfl
  have u : role rotates Q true false := by
    unfold role
    rw [conflict]
    exact (s false).1
  cases (s true).2 false u
def listed (v : Option Bool) (x k : Bool) := x = true ∧ v ≠ some k
def alternatives (_ _ : Option Bool) := True
theorem both_at_start (B : Nat → Term (Option Bool) Bool) :
    (∀ k, listed none true k) ∧
    (∀ k, Path alternatives none (some k) ∧
      ¬listed (some k) true k ∧ listed (some k) true (!k)) ∧
    tracks alternatives B none true listed one := by
  refine ⟨fun k => ⟨rfl,by simp⟩,?_,(criterion _ _ _ _ _ _).mpr ?_⟩
  · intro k
    exact ⟨.next .here trivial,fun h => h.2 rfl,by cases k <;> simp [listed]⟩
  intro v _
  refine ⟨?_,fun y h => by obtain ⟨_,e,_⟩ := h; exact e⟩
  cases v with
  | none => exact ⟨true,rfl,by simp⟩
  | some k => exact ⟨!k,by cases k <;> simp [listed]⟩
end Exchange

end Philosophy.Arguments.Naming
end
