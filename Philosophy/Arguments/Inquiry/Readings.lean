module

public import Philosophy.Arguments.Inquiry.Reconstruction

/-!
# Plato — Meno’s paradox of inquiry

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Inquiry

/-!
## Alternative premises

Can separately solvable tasks become unrecognizable when a learner does not know how replies
are encoded?
-/

namespace Alternatives
open Reconstruction
def localTask (flip : Bool) : Problem Bool Bool Unit :=
  ⟨fun _ => True, id, fun x _ => if flip then !x else x⟩

theorem separate_plans (flip : Bool) : Inquiry (localTask flip) := by
  constructor
  · rintro ⟨a,h⟩
    exact Bool.noConfusion ((h false trivial).symm.trans (h true trivial))
  refine ⟨.ask () (.give (!flip)) (.give flip), ?_⟩
  intro x _
  cases flip <;> cases x <;> rfl

def combined (tag : Bool → Bool) : Problem (Bool × Bool) Bool Bool :=
  ⟨fun _ => True, Prod.snd, fun w q =>
    if q then (localTask w.1).reply w.2 () else tag w.1⟩

theorem same_transcript (tag : Bool → Bool) (blind : tag false = tag true) :
    ¬ Recognize (combined tag) true := by
  rintro ⟨test,h⟩
  have replies : (combined tag).reply (false,true) = (combined tag).reply (true,false) := by
    funext q
    cases q
    · exact blind
    rfl
  have yes := (h (false,true) trivial).mpr rfl
  rw [replies] at yes
  exact Bool.noConfusion ((h (true,false) trivial).mp yes)

theorem calibrate (tag : Bool → Bool) : Find (combined tag) ↔ tag false ≠ tag true := by
  constructor
  · exact fun h e => same_transcript tag e (recognize_of_find _ h true)
  intro split
  let straight : Plan Bool Bool := .ask true (.give true) (.give false)
  let inverse : Plan Bool Bool := .ask true (.give false) (.give true)
  refine ⟨.ask false (if tag false then straight else inverse)
    (if tag false then inverse else straight), ?_⟩
  rintro ⟨mode,answer⟩ _
  cases hf : tag false <;> cases ht : tag true <;> cases mode <;> cases answer <;>
    simp_all [run, combined, localTask, straight, inverse]

theorem anchor_example :
    Find (combined id) ∧ ¬ Find (combined (fun _ => false)) ∧ ¬ Already (combined id) := by
  refine ⟨(calibrate _).mpr (by decide), fun h => (calibrate _).mp h rfl, ?_⟩
  rintro ⟨a,h⟩
  exact Bool.noConfusion ((h (false,false) trivial).symm.trans (h (false,true) trivial))
end Alternatives

/-!
## Boundary case

Can the boy pick out the line that doubles the area before learning its name?
-/

namespace Boundary
open Reconstruction Reconstruction.Square Reconstruction.Square.Side

theorem fallback :
    Solves square plan ∧ square.reply diagonal (four,4) = false ∧
    square.reply diagonal (three,5) = false ∧
    run (square.reply diagonal) plan = diagonal ∧
    diagonal ∈ outputs plan :=
  ⟨square_inquiry.2.1,rfl,rfl,rfl, by simp [plan, outputs]⟩

theorem missing (t : Plan (Side × Nat) Side) (h : diagonal ∉ outputs t) :
    ¬ Solves square t := by
  intro ok
  apply h
  have v := output_mem (square.reply diagonal) t
  rw [ok diagonal True.intro] at v
  exact v

/-- Two presentations after the rejected guesses. Exactly one offered
    segment connects opposite corners. The order of the offers changes. -/
inductive Prompt where
  | firstGuess | secondGuess | name | firstAcross
open Prompt

def read (showCorners : Bool) (d : Bool) : Prompt → Bool
  | firstGuess => square.reply diagonal (four,4)
  | secondGuess => square.reply diagonal (three,5)
  | name => true
  | firstAcross => showCorners && d

def pointing (visible : Bool) : Problem Bool Bool Prompt :=
  ⟨fun _ => True, id, read visible⟩
def word : Problem Bool Side Prompt :=
  ⟨fun _ => True, fun _ => diagonal, read false⟩

theorem recital : Solves word (.give diagonal) ∧
    ¬ Find (pointing false) ∧ ¬ Recognize (pointing false) true := by
  refine ⟨fun _ _ => rfl, obstruction (pointing false) false true trivial trivial
    (by intro q; cases q <;> rfl) (by decide), ?_⟩
  rintro ⟨t,h⟩
  have same : (pointing false).reply true = (pointing false).reply false := by
    funext q
    cases q <;> rfl
  have yes := (h true trivial).mpr rfl
  rw [same] at yes
  exact Bool.noConfusion ((h false trivial).mp yes)

def identify : Plan Prompt Bool := .ask firstAcross (.give true) (.give false)

theorem transfer : Inquiry (pointing true) ∧ Solves (pointing true) identify ∧
    ∀ a, Recognize (pointing true) a := by
  have ok : Solves (pointing true) identify := by intro d _; cases d <;> rfl
  refine ⟨⟨?_, identify, ok⟩, ok, recognize_of_find _ ⟨identify,ok⟩⟩
  rintro ⟨a,h⟩
  exact Bool.noConfusion ((h false trivial).symm.trans (h true trivial))

/-- An independent comparison of four and two equal pieces. The
    dissection and congruence are explicit inputs to the comparison. -/
def account (piece original newArea : Nat) :=
  0 < piece ∧ original = 2 * piece ∧ newArea = 4 * piece

theorem comparison (piece original newArea : Nat)
    (h : account piece original newArea) :
    newArea = 2 * original ∧ original < newArea := by
  unfold account at h
  omega

theorem retest :
    account 2 4 (area diagonal diagonal) ∧
    (∀ d, run ((pointing true).reply d) identify = d) ∧
    ¬ account 2 4 (area diagonal three) ∧ area diagonal three ≠ 2 * 4 := by
  exact ⟨by unfold account area report; decide, fun d => transfer.2.1 d trivial,
    by unfold account area report; decide, by decide⟩

/-- The locations in the display are marked by their position. Link
    each position to the relevant count, then test a premature guess. -/
def candidate (d answer : Bool) : Side := if answer = d then diagonal else three

theorem identifies_area (d answer : Bool) :
    account 2 4 (area diagonal (candidate d answer)) ↔
    answer = run ((pointing true).reply d) identify := by
  rw [retest.2.1]
  unfold candidate
  by_cases h : answer = d
  · rw [ite_eq_left h] <;> exact iff_of_true retest.1 h
  · rw [ite_eq_right h] <;> exact iff_of_false retest.2.2.1 h

/-- Two equally good diagonals at an unmarked square. Rotate by a
    quarter turn. On these two objects rotation acts by interchange. -/
def good (_ : Bool) := doubleArea diagonal diagonal
def neutral (pick : Unit → Bool) := pick () = !(pick ())

theorem rotation :
    (∀ a, good a ↔ good (!a)) ∧
    (∃ pick : Unit → Bool, good (pick ())) ∧
    ¬ ∃ pick : Unit → Bool, good (pick ()) ∧ neutral pick := by
  refine ⟨fun _ => Iff.rfl, ⟨fun _ => true, rfl⟩, ?_⟩
  rintro ⟨pick,_,h⟩
  unfold neutral at h
  cases e : pick () <;> rw [e] at h <;> contradiction

end Boundary

/-!
## Related arguments

How far can a known universal answer Meno's question about recognizing a discovery?
-/

namespace Exchange
open Reconstruction
variable {W A Q : Type}

def Uniform (p : Problem W A Q) (tag : Q → A) :=
  ∀ w, p.possible w → ∀ i, p.reply w i = true → tag i = p.answer w

def Default (p : Problem W A Q) (qs : List Q) (d : A) :=
  ∀ w, p.possible w → (∀ q ∈ qs, p.reply w q = false) → d = p.answer w

def scan (tag : Q → A) (d : A) : List Q → Plan Q A
  | [] => .give d
  | i :: qs => .ask i (.give (tag i)) (scan tag d qs)

theorem enough (p : Problem W A Q) (tag : Q → A) (all : Uniform p tag)
    (d : A) (qs : List Q) (remaining : Default p qs d) :
    Solves p (scan tag d qs) := by
  intro w hw
  have aux (xs : List Q)
      (miss : (∀ i ∈ xs, p.reply w i = false) → d = p.answer w) :
      run (p.reply w) (scan tag d xs) = p.answer w := by
    induction xs with
    | nil => exact miss (by simp)
    | cons i tail ih =>
      cases h : p.reply w i with
      | true => simpa [run,scan,h] using all w hw i h
      | false =>
        simp only [scan,run,h,Bool.false_eq_true,ite_false]
        apply ih
        intro t
        exact miss (by simpa [h] using t)
  exact aux _ (remaining w hw)

def negative : Plan Q A → List Q
  | .give _ => []
  | .ask i _ no => i :: negative no

theorem read_negative (p : Problem W A Q) (t : Plan Q A) (w : W)
    (h : ∀ i ∈ negative t, p.reply w i = false) :
    run (p.reply w) t = run (fun _ => false) t := by
  induction t with
  | give => rfl
  | ask i _ no _ ih =>
    have z := h i List.mem_cons_self
    simp [run,z]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem required (p : Problem W A Q) (f : Find p) : ∃ qs d, Default p qs d := by
  obtain ⟨t,h⟩ := f
  refine ⟨negative t,run (fun _ => false) t,?_⟩
  intro w hw all
  exact (read_negative p t w all).symm.trans (h w hw)

theorem recognition [DecidableEq A] (p : Problem W A Q) (tag : Q → A)
    (all : Uniform p tag) (w : W) :
    (∃ qs d, Default p qs d) ↔
    (∃ menu : List A, ∀ v, p.possible v → p.answer v ∈ menu) ∧ ∀ a, Recognize p a := by
  rw [← criterion p w]
  exact ⟨fun ⟨qs,d,h⟩ => ⟨_,enough p tag all d qs h⟩,required p⟩

structure Instance where
  kind : Bool
  property : Bool

def belongs (w : Instance) (new : Bool) := if new then w.kind else true
def has (w : Instance) (new : Bool) := if new then w.property else true
def allKinds (w : Instance) := ∀ i, belongs w i = true → has w i = true
def alreadySeen (w : Instance) :=
  ∀ i, (∀ v : Instance, belongs v i = true) → has w i = true

def task (scope : Instance → Prop) : Problem Instance Bool Unit :=
  ⟨scope,Instance.property,fun w _ => w.kind⟩

theorem aristotle :
    Uniform (task allKinds) (fun _ => true) ∧
    ¬ Already (task allKinds) ∧
    (∀ w, alreadySeen w) ∧ ¬ Uniform (task alreadySeen) (fun _ => true) := by
  have prev (w : Instance) : alreadySeen w := by
    intro i h
    cases i
    · rfl
    have impossible : false = true := h ⟨false,false⟩
    cases impossible
  refine ⟨fun _ ok _ h => (ok true h).symm,?_,prev,?_⟩
  · rintro ⟨a,h⟩
    have y : a = true := h ⟨true,true⟩ (by intro i _;cases i <;> rfl)
    have n : a = false := h ⟨false,false⟩ (by intro i;cases i <;> simp [has,belongs])
    exact Bool.false_ne_true (n.symm.trans y)
  intro h
  exact (Ne.symm Bool.false_ne_true) (h ⟨true,false⟩ (prev _) () rfl)

theorem limits :
    ¬ Find (task allKinds) ∧ ¬ Recognize (task allKinds) true ∧
    ¬ Find (task alreadySeen) := by
  have u : allKinds ⟨false,true⟩ := by intro i _;cases i <;> rfl
  have v : allKinds ⟨false,false⟩ := by intro i;cases i <;> simp [has,belongs]
  refine ⟨obstruction _ ⟨false,true⟩ ⟨false,false⟩ u v (fun _ => rfl) (Ne.symm Bool.false_ne_true),?_,
    obstruction _ ⟨true,true⟩ ⟨true,false⟩ (aristotle.2.2.1 _) (aristotle.2.2.1 _)
      (fun _ => rfl) (Ne.symm Bool.false_ne_true)⟩
  rintro ⟨t,h⟩
  exact (Ne.symm Bool.false_ne_true) ((h ⟨false,false⟩ v).mp ((h ⟨false,true⟩ u).mpr rfl))

theorem overlap (p : Problem W A Q) (tag : Q → A) (ok : Uniform p tag)
    {i j : Q} {w : W} (live : p.possible w) (a : p.reply w i = true) (b : p.reply w j = true) :
    tag i = tag j :=
  (ok w live i a).trans (ok w live j b).symm

def nested : Problem (Bool × Bool) Bool Bool :=
  ⟨fun _ => True,Prod.fst,fun w q => if q then w.1 && w.2 else w.1⟩

theorem consistent :
    Uniform nested (fun _ => true) ∧ ¬ Uniform nested id ∧
    Inquiry nested ∧ Default nested [false] false ∧
    ∀ answer, Recognize nested answer := by
  have both : Uniform nested (fun _ => true) := by
    rintro ⟨w,v⟩ _ q
    cases w <;> cases q <;> simp [nested]
  have remaining : Default nested [false] false :=
    fun _ _ h => (h false List.mem_cons_self).symm
  have f : Find nested := ⟨_,enough _ _ both false _ remaining⟩
  refine ⟨both,fun m => Bool.false_ne_true
    (overlap nested id m (w := (true,true)) (i := false) (j := true) trivial rfl rfl),
    ⟨?_,f⟩,remaining,recognize_of_find nested f⟩
  rintro ⟨a,ha⟩
  exact Bool.false_ne_true ((ha (false,false) trivial).symm.trans (ha (true,false) trivial))

def unlimited : Problem (Nat × Bool) Bool (Nat × Bool) :=
  ⟨fun _ => True,Prod.snd,fun w q => decide (q = w)⟩

theorem infinite_types :
    Uniform unlimited Prod.snd ∧
    (∀ w, ∃ q, unlimited.reply w q = true) ∧
    (∀ w, unlimited.answer w ∈ [true,false]) ∧
    ¬ (∃ qs d, Default unlimited qs d) ∧ ¬ Find unlimited := by
  have reject : ¬ (∃ qs d, Default unlimited qs d) := by
    rintro ⟨qs,d,ok⟩
    obtain ⟨n,large⟩ := above (qs.map Prod.fst)
    have z : d = !d := ok (n,!d) trivial (by
      intro q h
      have ne : q ≠ (n,!d) := by
        rintro rfl
        exact Nat.lt_irrefl n (large _ (List.mem_map.mpr ⟨_,h,rfl⟩))
      simp [unlimited,ne])
    cases d <;> cases z
  refine ⟨?_,fun w => ⟨w,by simp [unlimited]⟩,?_,reject,fun f => reject (required _ f)⟩
  · intro w _ q h
    exact congrArg Prod.snd (of_decide_eq_true h)
  rintro ⟨_,b⟩
  cases b <;> simp [unlimited]

def covered : Problem (Nat × Bool) Bool (Nat × Bool) :=
  { unlimited with reply := fun w q =>
    if q = (0,true) then w.2 else unlimited.reply w q }

theorem new_check :
    Uniform covered Prod.snd ∧ Default covered [(0,true)] false ∧ Inquiry covered ∧
    ∀ b, Recognize covered b := by
  have sound : Uniform covered Prod.snd := by
    intro w _ q h
    by_cases eq : q = (0,true)
    · subst q
      exact (show w.2 = true by simpa [covered] using h).symm
    exact infinite_types.1 w trivial q (by simpa [covered,eq] using h)
  have rest : Default covered [(0,true)] false :=
    fun w _ h => (show w.2 = false by simpa [covered] using h (0,true) List.mem_cons_self).symm
  have f : Find covered := ⟨_,enough _ _ sound false _ rest⟩
  refine ⟨sound,rest,⟨?_,f⟩,recognize_of_find covered f⟩
  rintro ⟨a,h⟩
  exact Bool.false_ne_true ((h (0,false) trivial).symm.trans (h (0,true) trivial))

def twoKinds : Problem (Nat × Bool) Bool Bool :=
  ⟨fun _ => True,Prod.snd,fun w i =>
    w.2 && if i then decide (w.1 ≠ 0) else decide (w.1 ≠ 1)⟩

theorem two_tests :
    Uniform twoKinds (fun _ => true) ∧ Default twoKinds [true,false] false ∧
    (∀ i d, ¬ Default twoKinds [i] d) ∧ Inquiry twoKinds ∧ ∀ b, Recognize twoKinds b := by
  have ok : Uniform twoKinds (fun _ => true) := by
    rintro ⟨n,x⟩ _ i h
    cases x <;> simp_all [twoKinds]
  have ends : Default twoKinds [true,false] false := by
    rintro ⟨n,x⟩ _ h
    have a := h true (by simp)
    have b := h false (by simp)
    cases x <;> simp_all [twoKinds]
  have find : Find twoKinds := ⟨_,enough _ _ ok _ _ ends⟩
  refine ⟨ok,ends,?_,⟨?_,find⟩,recognize_of_find _ find⟩
  · intro i d h
    have a : d = false := h (0,false) trivial (by simp [twoKinds])
    have b : d = true := h (if i then 0 else 1,true) trivial (by cases i <;> simp [twoKinds])
    exact Bool.false_ne_true (a.symm.trans b)
  rintro ⟨a,h⟩
  exact Bool.false_ne_true ((h (0,false) trivial).symm.trans (h (0,true) trivial))

def remembers (p : Problem W A Q) (w : W) (guide : Nat → Plan Q A) :=
  ∀ i, run (p.reply w) (guide i) = run (p.reply w) (guide 0)

theorem guide (p : Problem W A Q) (w : W) (g : Nat → Plan Q A)
    (starts : run (p.reply w) (g 0) = p.answer w) :
    (∀ i, run (p.reply w) (g i) = p.answer w) ↔ remembers p w g := by
  exact ⟨fun h i => (h i).trans starts.symm,fun h i => (h i).trans starts⟩

namespace Geometry
open Square Square.Side
def ask : Bool → Side × Nat
  | true => (four,4)
  | false => (three,5)

def tag (i : Bool) := (ask i).1
def table (offered : Bool → Bool) : Problem Side Side Bool :=
  ⟨fun _ => True,id,fun w q => offered q && square.reply w (ask q)⟩

theorem material (offer : Bool → Bool) : Uniform (table offer) tag := by
  intro w _ i yes
  cases w <;> cases i <;> simp_all [table,tag,ask,square,report]

theorem transfer (offer : Bool → Bool) :
    Inquiry (table offer) ↔ offer true = true ∧ offer false = true := by
  constructor
  · intro h
    constructor
    · cases z : offer true with
      | true => rfl
      | false =>
        exact False.elim (obstruction _ four diagonal trivial trivial
          (by intro i; cases i <;> simp [table,z,square,ask,report]) (show four ≠ diagonal by decide) h.2)
    cases z : offer false with
    | true => rfl
    | false =>
      exact False.elim (obstruction _ three diagonal trivial trivial
        (by intro i; cases i <;> simp [table,z,square,ask,report]) (show three ≠ diagonal by decide) h.2)
  rintro ⟨a,b⟩
  have rest : Default (table offer) [true,false] diagonal := by
    intro w _ miss
    have x := miss true (by simp)
    have y := miss false (by simp)
    cases w <;> simp_all [table,square,ask,report]
  refine ⟨?_,_,enough _ tag (material _) _ _ rest⟩
  rintro ⟨v,h⟩
  exact (show four ≠ three by decide) ((h four trivial).symm.trans (h three trivial))

theorem recovery (offer : Bool → Bool) (a : offer true = true) (b : offer false = true) :
    Solves (table offer) (scan tag diagonal [true,false]) ∧
    (∀ answer, Recognize (table offer) answer) ∧
    (∀ w, doubleArea w (run ((table offer).reply w) (scan tag diagonal [true,false]))) := by
  have equals (w) : run ((table offer).reply w) (scan tag diagonal [true,false]) =
      run (square.reply w) plan := by
    simp [run,scan,plan,table,tag,ask,a,b]
  have solves : Solves (table offer) (scan tag diagonal [true,false]) :=
    fun w _ => (equals w).trans (square_inquiry.2.1 w trivial)
  exact ⟨solves,recognize_of_find _ ⟨_,solves⟩,
    fun w => (specification ..).mpr (solves w trivial)⟩

def silent := table (fun _ => false)
def keep : Nat → Plan Bool Side := fun _ => .give diagonal
def lose : Nat → Plan Bool Side
  | 0 => .give diagonal
  | _ + 1 => .give three

theorem opinion :
    (∀ i, run (silent.reply diagonal) (keep i) = silent.answer diagonal) ∧
    run (silent.reply diagonal) (lose 0) = silent.answer diagonal ∧
    run (silent.reply diagonal) (lose 1) ≠ silent.answer diagonal ∧
    ¬ remembers silent diagonal lose ∧ ¬ Solves silent (keep 0) ∧
    ¬ Recognize silent diagonal ∧ ¬ Find silent := by
  have miss : run (silent.reply diagonal) (lose 1) ≠ silent.answer diagonal :=
    (show three ≠ diagonal by decide)
  have no : ¬ Recognize silent diagonal := by
    rintro ⟨t,h⟩
    exact (show diagonal ≠ four by decide)
      ((h four trivial).mp ((h diagonal trivial).mpr rfl))
  exact ⟨(guide silent diagonal keep rfl).mpr (fun _ => rfl),rfl,miss,
    fun r => miss ((guide _ _ _ rfl).mpr r 1),fun s =>
      (show diagonal ≠ four by decide) (s four trivial),no,
    fun f => no (recognize_of_find silent f _)⟩

end Geometry

def converse (w : Instance) := w.property = true → w.kind = true
def plus (r : Instance → Prop) := task (fun w => r w ∧ converse w)

theorem contribution :
    (∀ r, Default (plus r) [()] false) ∧
    ¬ Find (plus alreadySeen) ∧
    Inquiry (plus allKinds) ∧ (∀ b, Recognize (plus allKinds) b) := by
  have rest (r) : Default (plus r) [()] false := by
    intro w h k
    have n : w.kind = false := k _ List.mem_cons_self
    change false = w.property
    cases z : w.property
    · rfl
    exact (Bool.false_ne_true (n.symm.trans (h.2 z))).elim
  have sound : Uniform (plus allKinds) (fun _ => true) :=
    fun w h => aristotle.1 w h.1
  have f : Find (plus allKinds) := ⟨_,enough _ _ sound _ _ (rest _)⟩
  have y : allKinds ⟨true,true⟩ := by intro i _;cases i <;> rfl
  have n : allKinds ⟨false,false⟩ := by intro i; cases i <;> simp [has,belongs]
  refine ⟨rest,obstruction _ ⟨true,true⟩ ⟨true,false⟩
    ⟨aristotle.2.2.1 _,fun _ => rfl⟩ ⟨aristotle.2.2.1 _,fun _ => rfl⟩
    (fun _ => rfl) (Ne.symm Bool.false_ne_true),⟨?_,f⟩,recognize_of_find _ f⟩
  rintro ⟨a,h⟩
  exact Bool.false_ne_true ((h ⟨false,false⟩ ⟨n,id⟩).symm.trans
    (h ⟨true,true⟩ ⟨y,id⟩))
end Exchange

end Philosophy.Arguments.Inquiry
end
