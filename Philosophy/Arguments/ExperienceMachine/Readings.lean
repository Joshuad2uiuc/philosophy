module

public import Philosophy.Arguments.ExperienceMachine.Reconstruction

/-!
# Nozick — The experience machine

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ExperienceMachine

/-!
## Alternative premises

Can paired refusal margins recover a preference for real authorship when attachment to the
status quo differs across scenarios?
-/

namespace Alternatives
open Reconstruction Career
-- All quantities are signed integers on a single scale.
def fits (out inside asym gap : Int) := ∃ a b : Int,
  0 ≤ a ∧ 0 ≤ b ∧ a-b ≤ asym ∧ b-a ≤ asym ∧
  out = gap + a ∧ inside = gap - b

theorem binary : ExperienceOnly (byScore (fun _ : Career => 10)) felt ∧
    ¬ ExperienceOnly (byScore (care wrote)) felt ∧
    margin (care wrote) novelist tank 2 false = 3 ∧
    margin (care wrote) novelist tank 2 true = -1 ∧
    0 < margin (fun _ => 10) novelist tank 1 false ∧
    margin (fun _ => 10) novelist tank 1 true < 0 :=
  ⟨inertia_only.1, original_underdetermines.2.2.2.2.2, by decide, by decide, inertia_only.2⟩

theorem interval (out inside asym gap : Int) :
    fits out inside asym gap ↔ inside ≤ gap ∧ gap ≤ out ∧
      out + inside - asym ≤ 2*gap ∧ 2*gap ≤ out + inside + asym := by
  constructor
  · rintro ⟨a,b,ha,hb,h1,h2,o,i⟩
    omega
  · intro h
    exact ⟨out-gap,gap-inside,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem identified (out inside g h : Int)
    (a : fits out inside 0 g) (b : fits out inside 0 h) :
    g = h ∧ 2*g = out + inside := by
  rw [interval] at a b
  omega

theorem threshold (asym : Int) (hn : 0 ≤ asym) :
    fits 3 (-1) asym 1 ∧ ((∀ g, fits 3 (-1) asym g → 0 < g) ↔ asym < 2) := by
  refine ⟨(interval ..).mpr (by omega), ?_⟩
  constructor
  · intro all
    by_cases small : asym < 2
    · exact small
    · have := all 0 ((interval ..).mpr (by omega))
      omega
  · intro small g fitsG
    rw [interval] at fitsG
    omega

theorem same_margins : fits 3 (-1) 4 (-1) ∧ fits 3 (-1) 4 0 ∧ fits 3 (-1) 4 1 :=
  ⟨(interval ..).mpr (by decide),(interval ..).mpr (by decide),(interval ..).mpr (by decide)⟩

end Alternatives

/-!
## Boundary case

Does matching public credit reveal a preference for writing itself?
-/

namespace Boundary
open Reconstruction

-- All real arrangements concern a finished book. A ninth
-- possibility is an experience without a book.
inductive Life where
  | volume (wroteIt named directed : Bool)
  | tank
  deriving DecidableEq
open Life

def feeling (_ : Life) : Unit := ()
structure Values where
  book : Int
  work : Int
  credit : Int
  direction : Int
  uncredited : Int
  undue : Int

def score (v : Values) : Life → Int
  | tank => 0
  | volume a c d => v.book + (if a then v.work else 0) +
      (if c then v.credit else 0) + (if d then v.direction else 0) -
      (if a && !c then v.uncredited else 0) - (if !a && c then v.undue else 0)

def edge (v : Values) (c d : Bool) :=
  score v (volume true c d) - score v (volume false c d)

theorem gaps (v : Values) (d : Bool) :
    edge v false d = v.work - v.uncredited ∧
    edge v true d = v.work + v.undue := by
  simp [edge,score]; omega

theorem matched (v : Values) (d : Bool) (cost : 0 ≤ v.uncredited)
    (prefer : Strict (byScore (score v)) (volume true false d) (volume false false d)) :
    0 < v.work ∧ ¬ ExperienceOnly (byScore (score v)) feeling := by
  have eq := (gaps v d).1
  have ord := (score_strict _ _ _).mp prefer
  unfold edge at eq
  exact ⟨by omega, duplicate _ _ (show feeling (volume true false d) =
    feeling (volume false false d) from rfl) prefer⟩

theorem paired (v : Values) (d : Bool) (balance : v.uncredited = v.undue) :
    edge v false d + edge v true d = 2 * v.work := by
  rw [(gaps v d).1,(gaps v d).2]
  omega

def deserving : Values := ⟨1,0,3,0,1,2⟩
def author : Values := ⟨1,2,0,0,0,0⟩
def director : Values := ⟨1,0,0,2,0,0⟩

theorem caution :
    deserving.work = 0 ∧
    Strict (byScore (score deserving)) (volume true true true) tank ∧
    edge deserving true true = 2 ∧ edge deserving false true = -1 ∧
    0 < edge deserving false true + edge deserving true true ∧
    ¬ExperienceOnly (byScore (score deserving)) feeling := by
  have h : Strict (byScore (score deserving)) (volume true true true) tank :=
    (score_strict _ _ _).mpr (by decide)
  exact ⟨rfl,h,rfl,rfl,by decide,duplicate _ _
    (show feeling (volume true true true) = feeling tank from rfl) h⟩

theorem agency :
    (∀ a c, score author (volume a c a) = score director (volume a c a)) ∧
    score author tank = score director tank ∧
    (∀ c, Strict (byScore (score author)) (volume true c false) (volume false c true)) ∧
    (∀ c, Strict (byScore (score director)) (volume false c true) (volume true c false)) := by
  refine ⟨?_,rfl,?_,?_⟩
  · intro a c; cases a <;> cases c <;> rfl
  · intro c; rw [score_strict]; cases c <;> decide
  · intro c; rw [score_strict]; cases c <;> decide

def fits (v : Values) (a : Int) :=
  ∃ w : Values, 0 ≤ w.uncredited ∧ 0 ≤ w.undue ∧ w.work = a ∧
    ∀ x, score w x = score v x

theorem range_of_work (v : Values) (a : Int) :
    fits v a ↔ edge v false false ≤ a ∧ a ≤ edge v true false := by
  constructor
  · rintro ⟨w,hs,hu,rfl,e⟩
    have lo := (gaps w false).1
    have hi := (gaps w false).2
    unfold edge at *
    rw [e,e] at lo hi
    omega
  · rintro ⟨lo,hi⟩
    rw [(gaps v false).1] at lo
    rw [(gaps v false).2] at hi
    refine ⟨⟨v.book,a,v.credit + v.work - a,v.direction,
      v.uncredited + a - v.work,v.undue + v.work - a⟩,?_,?_,rfl,?_⟩
    · change 0 ≤ v.uncredited + a - v.work
      omega
    · change 0 ≤ v.undue + v.work - a
      omega
    · intro x
      cases x with
      | tank => rfl
      | volume a c d => cases a <;> cases c <;> simp [score] <;> omega

theorem three_readings :
    fits deserving (-1) ∧ fits deserving 0 ∧ fits deserving 2 ∧ ¬fits deserving 3 := by
  simp only [range_of_work]
  decide

-- Use the same lives, changing one evaluation condition. Consent to
-- anonymous publication is stipulated to remove the missing-credit loss.
def voluntary (v : Values) : Values := {v with uncredited := 0}

theorem voluntary_gap (v : Values) (d : Bool) :
    edge (voluntary v) false d = v.work ∧
    (Strict (byScore (score (voluntary v))) (volume true false d)
      (volume false false d) ↔ 0 < v.work) := by
  have e : edge (voluntary v) false d = v.work := by
    rw [(gaps _ _).1]; simp [voluntary]
  refine ⟨e,?_⟩
  rw [score_strict]
  unfold edge at e
  omega

theorem commissioned (v : Values) :
    let choose := volume false false true
    let receive := volume false false false
    (Strict (byScore (score v)) choose receive ↔ 0 < v.direction) ∧
      (Strict (byScore (score v)) choose receive →
        ¬ExperienceOnly (byScore (score v)) feeling) := by
  dsimp
  constructor
  · rw [score_strict]; simp [score]; omega
  · exact fun h => duplicate _ _ (show feeling (volume false false true) =
      feeling (volume false false false) from rfl) h

theorem separation :
    Strict (byScore (score director)) (volume false false true) (volume false false false) ∧
    ¬Strict (byScore (score author)) (volume false false true) (volume false false false) ∧
    edge (voluntary deserving) false true = 0 ∧
    edge (voluntary author) false true = 2 ∧
    ∃ b : Int, 0 ≤ b ∧
      0 < margin (score director) (volume false false true) (volume false false false) b false ∧
      margin (score director) (volume false false true) (volume false false false) b true < 0 := by
  exact ⟨(commissioned _).1.mpr (by decide),fun h =>
    (by decide : ¬ 0 < author.direction) ((commissioned _).1.mp h),
    rfl,rfl,refusal_fits_any_ranking _ _ _⟩
end Boundary

/-!
## Related arguments

If the machine delivers the real result, does living one’s life require performing the act,
being able to refuse it, or both?
-/

namespace Exchange
open Reconstruction

inductive Setting where | free | standby | delegate | fixed deriving DecidableEq
open Setting

-- Signal true predicts approval. The machine either stands ready to force
-- publication, executes the author's wishes for them, or always imposes it.
def takesOver (s : Setting) (signal : Bool) : Bool :=
  match s with
  | free => false
  | standby => !signal
  | delegate | fixed => true
def publishes (s : Setting) (signal will : Bool) :=
  if takesOver s signal then (if s matches delegate then will else true) else will
def own (s : Setting) (signal will : Bool) :=
  !takesOver s signal && will

def Veto (s : Setting) (C : Bool → Bool → Prop) :=
  ∃ b, C b false ∧ publishes s b false = false
def accurate (b w : Bool) := b = w

theorem actual (judge : Bool → Bool → Bool → Prop) (ordinary : judge false true true) :
    judge (takesOver standby true) true (publishes standby true true) ∧
    own standby true true = true ∧
    (∀ b w, accurate b w → publishes standby b w = true) ∧
    ¬ Veto standby accurate ∧ Veto free accurate := by
  refine ⟨ordinary,rfl,?_,?_,⟨false,rfl,rfl⟩⟩
  · rintro b w (rfl : b = w)
    cases b <;> rfl
  · rintro ⟨b,(h : b = false),e⟩
    subst b
    cases e

theorem warning (C : Bool → Bool → Prop) :
    (Veto standby C ↔ C true false) ∧
    ((∀ b w, C b w → publishes standby b w = true) ↔ ¬ C true false) := by
  constructor
  · constructor
    · rintro ⟨b,h,g⟩
      cases b
      · cases g
      · exact h
    · exact fun h => ⟨true,h,rfl⟩
  · constructor
    · exact fun h e => Bool.noConfusion (h true false e)
    · intro h b w s
      cases b <;> cases w <;> first | rfl | exact (h s).elim

theorem roles (s : Setting) :
    publishes s true true = true ∧
    (own s true true = true ↔ s = free ∨ s = standby) ∧
    (Veto s accurate ↔ s = free ∨ s = delegate) := by
  cases s <;> simp [Veto,accurate,publishes,own,takesOver]

def trace (_ : Setting) := true
structure Values where
  direct : Int
  control : Int
  joint : Int

def value (v : Values) (s : Setting) : Int :=
  match s with
  | free => v.direct + v.control + v.joint
  | standby => v.direct
  | delegate => v.control
  | fixed => 0

theorem grounding (v : Values) (s : Setting) :
    value v s =
      (if own s true true then v.direct else 0) +
      (if s = free ∨ s = delegate then v.control else 0) +
      (if s = free then v.joint else 0) := by
  cases s <;> simp [value,own,takesOver]

theorem test (v : Values) :
    ExperienceOnly (byScore (value v)) trace ↔
      v.direct = 0 ∧ v.control = 0 ∧ v.joint = 0 := by
  rw [simulation_test _ _ (fun _ => fixed) (fun _ => rfl)]
  change (∀ s, value v fixed ≤ value v s ∧ value v s ≤ value v fixed) ↔ _
  constructor
  · intro h
    have a := h free
    have b := h standby
    have c := h delegate
    simp [value] at a b c
    omega
  · rintro ⟨a,b,c⟩ s
    cases s <;> simp [value,a,b,c]

theorem rival :
    let a : Values := ⟨1,0,0⟩
    let b : Values := ⟨0,1,0⟩
    (∀ v, v = a ∨ v = b →
      Strict (byScore (value v)) free fixed ∧ ¬ExperienceOnly (byScore (value v)) trace) ∧
    Strict (byScore (value a)) standby delegate ∧
    Strict (byScore (value b)) delegate standby := by
  simp only [score_strict,test]
  constructor
  · rintro v (rfl|rfl) <;> decide
  · decide

theorem three_lives :
    let v : Values := ⟨1,0,0⟩
    let w : Values := ⟨1,1,-1⟩
    (∀ s, s ≠ delegate → value v s = value w s) ∧
    value v delegate ≠ value w delegate ∧ value w free = value w standby ∧
    Strict (byScore (value w)) delegate fixed := by
  simp only [score_strict]
  constructor
  · intro s h
    cases s <;> first | rfl | exact (h rfl).elim
  · decide

theorem effects (v : Values) :
    value v free - value v standby = v.control + v.joint ∧
    value v delegate - value v fixed = v.control ∧
    ((value v free = value v standby ∧ value v delegate = value v fixed) ↔
      v.control = 0 ∧ v.joint = 0) := by
  simp [value]
  omega

-- One additional contingency is possible in the fallible model.
def options (miss : Bool) (b w : Bool) :=
  accurate b w ∨ (miss = true ∧ b = true ∧ w = false)
def revised (miss : Bool) (v : Values) (s : Setting) :=
  if miss && (s == standby) then value v free else value v s

theorem correction (miss : Bool) (v : Values) :
    (Veto standby (options miss) ↔ miss = true) ∧
    (revised miss v free - revised miss v standby =
      if miss then 0 else v.control + v.joint) ∧
    (ExperienceOnly (byScore (revised miss v)) trace ↔
      v.control = 0 ∧ v.direct + v.joint = 0 ∧ (miss = false → v.direct = 0)) := by
  rw [(warning _).1,simulation_test _ _ (fun _ => fixed) (fun _ => rfl)]
  simp only [byScore]
  constructor
  · simp [options,accurate]
  constructor
  · cases miss <;> simp [value,revised] <;> omega
  constructor
  · intro h
    have a := h free
    have b := h standby
    have c := h delegate
    cases miss <;> simp [revised,value] at a b c ⊢ <;> omega
  · rintro ⟨a,b,c⟩ s
    cases miss <;> cases s <;> simp [revised,value] at * <;> omega

theorem change :
    let v : Values := ⟨1,0,-1⟩
    ¬ExperienceOnly (byScore (revised false v)) trace ∧
    ExperienceOnly (byScore (revised true v)) trace := by
  simp [ (correction _ _).2.2 ]

theorem reports (v : Values) :
    (∃ bonus, 0 ≤ bonus ∧ 0 < margin (value v) standby fixed bonus false ∧
      margin (value v) standby fixed bonus true < 0) ∧
    (∀ b, 0 ≤ b → 0 < margin (value v) standby fixed b true →
       0 < v.direct ∧ ¬ExperienceOnly (byScore (value v)) trace) := by
  refine ⟨refusal_fits_any_ranking _ _ _,?_⟩
  intro b hb h
  refine ⟨?_,reverse_switch _ _ standby fixed rfl b hb h⟩
  simp [margin,value] at h
  omega

theorem updated_roles (miss : Bool) (s : Setting) :
    (Veto s (options miss) ↔
      s = free ∨ s = delegate ∨ (miss = true ∧ s = standby)) ∧
    (publishes s true true = true ∧
      (own s true true = true ↔ s = free ∨ s = standby)) := by
  refine ⟨?_,(roles s).1,(roles s).2.1⟩
  cases s <;> cases miss <;>
    simp [Veto,options,accurate,publishes,takesOver]

-- The same promise can be understood as ensuring the result or as
-- personally executing the act. Here all four actual results are identical.
def meets (personal : Bool) (s : Setting) :=
  if personal then own s true true else publishes s true true

theorem duty :
    let welfare := value ⟨0,0,0⟩
    let choice := fun personal s => welfare s + if meets personal s then 1 else 0
    ExperienceOnly (byScore welfare) trace ∧
    ExperienceOnly (byScore (choice false)) trace ∧
    (choice true = value ⟨1,0,0⟩) ∧
    ¬ ExperienceOnly (byScore (choice true)) trace ∧
    Strict (byScore (choice true)) standby delegate := by
  intro welfare choice
  have e : choice true = value ⟨1,0,0⟩ := by funext s; cases s <;> rfl
  refine ⟨(test _).2 ⟨rfl,rfl,rfl⟩,?_,e,?_,?_⟩
  · rw [trace_criterion]
    intro x y _
    cases x <;> cases y <;> exact Int.le_refl _
  · rw [e,test]
    decide
  · rw [e,score_strict]
    decide
end Exchange

end Philosophy.Arguments.ExperienceMachine
end
