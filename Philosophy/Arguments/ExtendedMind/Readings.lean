module

public import Philosophy.Arguments.ExtendedMind.Reconstruction

/-!
# Clark and Chalmers — The extended mind

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ExtendedMind

/-!
## Alternative premises

Does comparing Otto with two internal memories change the interference objection?
-/

namespace Alternatives
open Reconstruction

def quick (n : Nat) : Case :=
  ⟨⟨some (.entered n),true,true,true,false⟩,none⟩

def eligible (b : Case → Nat → Prop) :=
  Anchored inga b ∧ Anchored quick b ∧ Parity extendedTest b

def minimal (x : Case) (n : Nat) :=
  extendedTest x = extendedTest (inga n) ∨ extendedTest x = extendedTest (quick n)

theorem compatible : eligible minimal := by
  have extract (x : Case) (n : Nat) (h : minimal x n) : guide x = some n := by
    rcases h with h|h <;> exact congrArg Prod.fst (congrArg Prod.fst h)
  constructor
  · exact fun p q => ⟨fun h => Option.some.inj (extract _ _ h),fun e => e ▸ Or.inl rfl⟩
  constructor
  · exact fun p q => ⟨fun h => Option.some.inj (extract _ _ h),fun e => e ▸ Or.inr rfl⟩
  · intro x y h q
    unfold minimal
    rw [h]

theorem criterion (x : Case) (n : Nat) :
    (∀ b, eligible b → b x n) ↔ minimal x n := by
  refine ⟨fun f => f _ compatible,?_⟩
  rintro (h|h) b ⟨a,c,p⟩
  · exact (p _ _ h n).mpr ((a _ _).mpr rfl)
  · exact (p _ _ h n).mpr ((c _ _).mpr rfl)

theorem restored (n : Nat) :
    ¬ Forced inga extendedTest (otto n) n ∧
    ∀ b, eligible b → ∀ q, b (otto n) q ↔ n = q := by
  exact ⟨(interference_contrast n).2.2.2.1,
    fun _ h q => (h.2.2 (otto n) (quick n) rfl q).trans (h.2.1 n q)⟩

theorem directory_open (n : Nat) :
    ∃ b c, eligible b ∧ eligible c ∧ b (directory n) n ∧ ¬ c (directory n) n := by
  refine ⟨fun x q => guide x = some q,minimal,?_,compatible,rfl,?_⟩
  · have h (i j : Nat) : some i = some j ↔ i = j := Option.some.injEq i j |>.to_iff
    exact ⟨h,h,fun _ _ eq _ => by dsimp only; rw [show guide _ = guide _ from
      congrArg Prod.fst (congrArg Prod.fst eq)]⟩
  · rintro (h|h) <;>
      exact Bool.noConfusion (Option.some.inj
        (show some false = some true from congrArg Prod.snd (congrArg Prod.fst h)))
end Alternatives

/-!
## Boundary case

Does updating more successfully than an internal memory suffice for the Twin Otto argument?
-/

namespace Boundary
open Reconstruction
abbrev Probe := Nat → Nat → Nat → Prop

-- The first update always succeeds in either model when the record is in use.
-- The internal benchmark's competing association matters on the next attempt.
def firstChange (x : Case) (a : Nat) :=
  let y := revise {x with core := {x.core with interference := false}} a
  {y with core := {y.core with interference := x.core.interference}}
def answer (x : Case) (a b : Nat) := guide (relearn (firstChange x a) b)
def covers (q : Probe) (x y : Case) :=
  withHistory x = withHistory y ∧
    ∀ a b t, q a b t → answer x a b = some t → answer y a b = some t
def transfers (q : Probe) (belief : Case → Nat → Prop) :=
  ∀ x y, covers q x y → ∀ n, belief x n → belief y n
def compelled (q : Probe) (x : Case) (n : Nat) :=
  ∀ belief, Anchored inga belief → transfers q belief → belief x n

def minimal (q : Probe) (x : Case) (n : Nat) := covers q (inga n) x

theorem min_model (q : Probe) : Anchored inga (minimal q) ∧ transfers q (minimal q) := by
  constructor
  · intro p n
    constructor
    · exact fun h => (distinguished n p (congrArg Prod.fst h.1)).symm
    · rintro rfl
      exact ⟨rfl,fun _ _ _ _ h => h⟩
  · intro x y h n hx
    exact ⟨hx.1.trans h.1,fun a b t k ok => h.2 _ _ _ k (hx.2 a b t k ok)⟩

theorem forced (q : Probe) (x : Case) (n : Nat) :
    compelled q x n ↔ covers q (inga n) x :=
  ⟨fun h => h _ (min_model q).1 (min_model q).2,
    fun h _ anchor tr => tr _ _ h n ((anchor n n).mpr rfl)⟩

def verified : Probe := fun _ b t => t = b
def contested : Probe := fun a b t => t = b ∨ t = a

theorem critical (q : Probe) (n : Nat) :
    compelled q (otto n) n ↔ ∀ a b, q a b a → b = a := by
  rw [forced]
  constructor
  · intro h a b p
    exact Option.some.inj (show some b = some a from h.2 a b a p rfl)
  · refine fun h => ⟨rfl,?_⟩
    intro a b t p r
    have e : a = t := Option.some.inj r
    subst t
    exact congrArg some (h a b p)

theorem controls (n : Nat) :
    compelled verified (otto n) n ∧ ¬compelled contested (otto n) n ∧
    ¬compelled verified (directory n) n ∧
    answer (inga n) 54 55 = some 54 ∧ answer (otto n) 54 55 = some 55 ∧
    guide (relearn (relearn (firstChange (inga n) 54) 55) 55) = some 55 ∧
    guide (relearn (relearn (firstChange (otto n) 54) 55) 55) = some 55 := by
  refine ⟨(critical _ _).mpr (fun _ _ h => Eq.symm h),?_,?_,rfl,rfl,rfl,rfl⟩
  · exact fun h => (by decide : (55:Nat) ≠ 54) ((critical _ _).mp h 54 55 (.inr rfl))
  · intro h
    have e := ((forced _ _ _).mp h).1
    cases (show some true = some false from congrArg Prod.snd e)

theorem rivals (n : Nat) :
    ∃ b c, Anchored inga b ∧ Anchored inga c ∧ transfers contested b ∧
      transfers contested c ∧ b (otto n) n ∧ ¬c (otto n) n := by
  have s := refine_profile distinguished history
  exact ⟨Least inga withHistory, minimal contested,
    fun p q => ⟨s p q,fun e => congrArg (withHistory ∘ inga) e⟩,
    (min_model _).1, fun _ _ h _ yes => h.1.symm.trans yes, (min_model _).2, rfl,
    fun eq => (controls n).2.1 ((forced _ _ _).mpr eq)⟩

def generous (x : Case) (p : Nat) :=
  minimal verified x p ∨ ∃ m, covers verified (otto m) x

theorem overcredit :
    Anchored inga generous ∧ transfers verified generous ∧
    (∀ m n, generous (otto m) n) := by
  refine ⟨?_,?_,fun m _ => .inr ⟨m,rfl,fun _ _ _ _ h => h⟩⟩
  · intro p q
    constructor
    · rintro (yes | ⟨m,h⟩)
      · exact ((min_model verified).1 p q).mp yes
      · have bad : some (54:Nat) = some 55 := h.2 54 55 55 rfl rfl
        cases bad
    · exact fun e => .inl (((min_model verified).1 p q).mpr e)
  · rintro x y h n (yes | ⟨m,g⟩)
    · exact .inl ((min_model verified).2 x y h n yes)
    · exact .inr ⟨m,g.1.trans h.1,fun a b t p k => h.2 _ _ _ p (g.2 a b t p k)⟩

def exclusive (b : Case → Nat → Prop) := ∀ x m n, b x m → b x n → m = n

theorem exclusive_twin (b : Case → Nat → Prop) (a : Anchored inga b)
    (t : transfers verified b) (ex : exclusive b) :
    b (otto 53) 53 ∧ b (otto 51) 51 ∧ ¬b (otto 51) 53 ∧ ¬Internal b := by
  have l := (controls 51).1 b a t
  have r := (controls 53).1 b a t
  have no : ¬b (otto 51) 53 := fun h => (by decide : (51:Nat) ≠ 53) (ex _ _ _ l h)
  exact ⟨r,l,no,fun i => no ((i (otto 53) (otto 51) rfl 53).mp r)⟩

theorem consistent (q : Probe) : exclusive (minimal q) := by
  intro x m n l h
  exact distinguished m n (congrArg Prod.fst (l.1.trans h.1.symm))

-- The frozen type permits an external entry paired with the same
-- interference disposition as Inga. Neither of the original Ottos has it.
def hesitant (n : Nat) : Case :=
  ⟨{outsideCore with interference := true},some (Record.entered n)⟩

theorem extra_population (q : Probe) (b : Case → Nat → Prop)
    (a : Anchored inga b) (t : transfers q b) : ¬Internal b := by
  have eq (n p : Nat) : b (hesitant n) p ↔ n = p := by
    have f : covers q (inga n) (hesitant n) := ⟨rfl,fun _ _ _ _ h => h⟩
    have g : covers q (hesitant n) (inga n) := ⟨rfl,fun _ _ _ _ h => h⟩
    exact Iff.trans ⟨t _ _ g p,t _ _ f p⟩ (a n p)
  intro inside
  exact (by decide : (51:Nat) ≠ 53)
    ((eq 51 53).mp ((inside (hesitant 53) (hesitant 51) rfl 53).mp ((eq 53 53).mpr rfl)))

def initial (x : Case) := ∃ n, x = inga n ∨ x = otto n

theorem limited_core :
    ∀ x y, initial x → initial y → x.core = y.core →
      ∀ p, generous x p ↔ generous y p := by
  rintro _ _ ⟨m,rfl|rfl⟩ ⟨n,rfl|rfl⟩ e p
  · have eq : m = n := by simpa [inga] using e
    rw [eq]
  · simp [inga,otto,outsideCore] at e
  · simp [inga,otto,outsideCore] at e
  · exact ⟨fun _ => overcredit.2.2 n p,fun _ => overcredit.2.2 m p⟩

-- The second field says whether the subject previously believed that address.
abbrev Trace := Case × Bool
def source (n : Nat) : Trace := (inga n,true)
def reentered (n : Nat) : Trace := (directory n,true)
def content (x : Trace) := (guide x.1,x.2)
def token (x : Trace) := (content x, history x.1)

theorem replacement (n : Nat) :
    Forced source content (reentered n) n ∧ ¬Forced source token (reentered n) n ∧
    Forced source token (otto n,true) n := by
  have ct : Separates source content := fun _ _ e => Option.some.inj (congrArg Prod.fst e)
  have tok : Separates source token := refine_profile ct (fun x => history x.1)
  refine ⟨(parity_criterion ct _ _).mpr rfl,?_,(parity_criterion tok _ _).mpr rfl⟩
  intro h
  have e := (parity_criterion tok _ _).mp h
  cases (show some false = some true from congrArg Prod.snd e)
end Boundary

/-!
## Related arguments

Does an external record preserve Otto’s belief when the same street could have been supplied by
a different writer?
-/

namespace Exchange
open Reconstruction

open Record
inductive Edit where
  | pass
  | backup (n : Nat)
  | replace (n : Nat)
  | erase
open Edit

def step : Edit → Option Record → Option Record
  | pass,x => x
  | backup n,none => some (supplied n)
  | backup _,some x => some x
  | replace n,_ => some (supplied n)
  | erase,_ => none

def run : List Edit → Option Record → Option Record
  | [],x => x
  | e::es,x => run es (step e x)
def actual (es : List Edit) (n : Nat) := run es (some (entered n))
def result (es : List Edit) (n : Nat) := (actual es n).map value
def acknowledged (es : List Edit) (n : Nat) := result es n = some n
def difference (es : List Edit) (n : Nat) :=
  acknowledged es n ∧ (run es none).map value ≠ some n
def traced (es : List Edit) (n : Nat) := actual es n = some (entered n)
def notebook (es : List Edit) (n : Nat) : Case := ⟨outsideCore,actual es n⟩

theorem baseline (es : List Edit) (n : Nat) :
    (Forced inga guide (notebook es n) n ↔ acknowledged es n) ∧
    (Forced inga withHistory (notebook es n) n ↔ traced es n) := by
  constructor
  · rw [parity_criterion distinguished]
    exact Iff.rfl
  rw [prior_criterion]
  exact ⟨fun h => h.2.2.2,fun p => ⟨rfl,rfl,rfl,p⟩⟩

theorem challenge (n : Nat) :
    traced [pass] n ∧ difference [pass] n ∧
    acknowledged [replace n] n ∧ ¬traced [replace n] n ∧
    traced [backup n] n ∧ ¬difference [backup n] n ∧
    ¬acknowledged [erase] n := by
  simp [traced,difference,acknowledged,result,actual,run,step,value]

def preserves : List Edit → Prop
  | [] => True
  | pass::es | backup _::es => preserves es
  | replace _::_ | erase::_ => False

theorem paths (es : List Edit) :
    (preserves es ∧ ∀ x, run es (some x) = some x) ∨
    (¬preserves es ∧ (∀ x, run es x = run es none) ∧
      ∀ m, run es none ≠ some (entered m)) := by
  have external (l : List Edit) (x : Option Record)
      (p : ∀ m, x ≠ some (entered m)) : ∀ m, run l x ≠ some (entered m) := by
    induction l generalizing x with
    | nil => exact p
    | cons e l ih =>
      apply ih
      cases e <;> cases x <;> simp_all [step]
  induction es with
  | nil => exact Or.inl ⟨trivial,fun _ => rfl⟩
  | cons e es ih =>
    rcases ih with ⟨h,p⟩|⟨h,p,q⟩
    · cases e with
      | pass | backup => exact Or.inl ⟨h,p⟩
      | replace n => exact Or.inr ⟨id,fun _ => rfl,external _ _ (by simp)⟩
      | erase => exact Or.inr ⟨id,fun _ => rfl,external _ _ (by simp)⟩
    right
    refine ⟨?_,fun x => (p _).trans (p _).symm,external _ _ (by simp)⟩
    cases e <;> simp_all [preserves]

def follows (es : List Edit) := ∀ n, acknowledged es n

theorem sensitivity (es : List Edit) (n : Nat) :
    (traced es n ↔ preserves es) ∧ (traced es n ↔ follows es) ∧
    (traced es n ↔ result es n ≠ result es (n+1)) ∧
    (difference es n → traced es n) := by
  rcases paths es with ⟨h,p⟩|⟨h,p,q⟩
  · have keep (m : Nat) : traced es m := p _
    have ok (m : Nat) : result es m = some m := by simp [result,actual,p,value]
    exact ⟨iff_of_true (keep n) h,iff_of_true (keep n) ok,
      iff_of_true (keep n) (by rw [ok,ok]; simp), fun _ => keep n⟩
  have no : ¬traced es n := fun t => q n ((p _).symm.trans t)
  have fixed (i : Nat) : result es i = (run es none).map value := congrArg _ (p _)
  have ne : ¬follows es := by
    intro f
    have k := (f 0).symm.trans (((fixed 0).trans (fixed 1).symm).trans (f 1))
    contradiction
  exact ⟨iff_of_false no h,iff_of_false no ne,
    iff_of_false no (fun diff => diff ((fixed n).trans (fixed _).symm)),
    fun d => (d.2 ((fixed _).symm.trans d.1)).elim⟩

-- If the other supplier is disabled, the assistant alone can write.
def schedule (assistantFirst enabled : Bool) (other : Nat) :=
  if enabled then [if assistantFirst then backup other else replace other] else []
def possibleCause (first : Bool) (n : Nat) :=
  ∃ enabled, difference (schedule first enabled n) n

theorem priority (n : Nat) :
    (∀ first, acknowledged (schedule first true n) n ∧
      ¬difference (schedule first true n) n ∧ possibleCause first n) ∧
    (∀ first, traced (schedule first true n) n ↔ first = true) ∧
    (∀ first, Forced inga withHistory (notebook (schedule first true n) n) n ↔
       first = true) := by
  have p (first : Bool) : traced (schedule first true n) n ↔ first = true := by
    cases first <;> simp [traced,actual,schedule,run,step]
  refine ⟨?_,p,fun x => (baseline _ _).2.trans (p x)⟩
  intro first
  have a : possibleCause first n := ⟨false,⟨rfl,by simp [schedule,run]⟩⟩
  exact ⟨by cases first <;> rfl,fun d => d.2 (by cases first <;> rfl),a⟩

theorem twins_after (es : List Edit) (h : preserves es)
    (b : Case → Nat → Prop) (a : Anchored inga b) (p : Parity withHistory b) :
    b (notebook es 53) 53 ∧ b (notebook es 51) 51 ∧ ¬b (notebook es 51) 53 ∧
    (notebook es 53).core = (notebook es 51).core ∧ ¬Internal b := by
  have eq (n : Nat) : notebook es n = otto n := by
    have f := (sensitivity es n).1.mpr h
    unfold notebook
    rw [show actual es n = some (entered n) from f]
    rfl
  rw [eq,eq]
  obtain ⟨u,v,w,z,e,_⟩ := twins a p
  exact ⟨u,v,w,z,e⟩

theorem testimony (n : Nat) :
    let x := notebook (schedule false true n) n
    ∃ b c, Anchored inga b ∧ Anchored inga c ∧
      Parity withHistory b ∧ Parity withHistory c ∧ b x n ∧ ¬c x n := by
  intro x
  refine ⟨Least inga guide,Least inga withHistory,
    fun p q => ⟨distinguished _ _,fun e => by rw [e]; rfl⟩,
    fun p q => ⟨refine_profile distinguished history _ _,fun e => by rw [e]; rfl⟩,
    fun _ _ eq => least_parity inga guide _ _ (congrArg Prod.fst eq),
    least_parity _ _,rfl,?_⟩
  intro e
  have bad : some false = some true := congrArg Prod.snd e
  contradiction

-- Device zero is the one consulted. A copy writes a new inscription
-- carrying its source's information. Changes on other devices leave it alone.
inductive Transfer where
  | copy (src dst : Nat)
  | lost (dst : Nat)
  | directoryWrite (dst number : Nat)
open Transfer
abbrev Bank := Nat → Option Record
def beginAt (n : Nat) : Bank := fun i => if i = 0 then some (entered n) else none
def write (b : Bank) (a : Transfer) : Bank :=
  match a with
  | copy i j => fun k => if k = j then b i else b k
  | lost j => fun k => if k = j then none else b k
  | directoryWrite j m => fun k => if k = j then some (supplied m) else b k
def useBank (tasks : List Transfer) (n : Nat) := tasks.foldl write (beginAt n)
def delivered (tasks : List Transfer) (n : Nat) : Case :=
  ⟨outsideCore,useBank tasks n 0⟩
def followsAt (tasks : List Transfer) (i : Nat) :=
  ∀ n, (useBank tasks n i).map value = some n
def intact (tasks : List Transfer) (n : Nat) := ∃ i, useBank tasks n i = some (entered n)

theorem rev_ind {A : Type} {p : List A → Prop} (xs : List A)
    (nil : p []) (append_singleton : ∀ l a, p l → p (l ++ [a])) : p xs := by
  have h : ∀ ys : List A, p ys.reverse := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons a ys ih =>
      rw [List.reverse_cons]
      exact append_singleton _ _ ih
  simpa using h xs.reverse

theorem storage (tasks : List Transfer) (i : Nat) :
    (∀ n, useBank tasks n i = some (entered n)) ∨
    (∃ y, (∀ n, useBank tasks n i = y) ∧ ∀ m, y ≠ some (entered m)) := by
  induction tasks using rev_ind generalizing i with
  | nil =>
    by_cases h : i = 0
    · left; simp [useBank,beginAt,h]
    exact Or.inr ⟨none,by simp [useBank,beginAt,h],by simp⟩
  | append_singleton ts t ih =>
    have step (n : Nat) : useBank (ts ++ [t]) n = write (useBank ts n) t := by
      simp [useBank]
    simp only [step]
    cases t with
    | copy src dst =>
      by_cases h : i = dst
      · simpa only [write,h,ite_true] using ih src
      simpa only [write,h,ite_false] using ih i
    | lost dst =>
      by_cases h : i = dst
      · exact Or.inr ⟨none,by simp [write,h],by simp⟩
      simpa only [write,h,ite_false] using ih i
    | directoryWrite dst m =>
      by_cases h : i = dst
      · exact Or.inr ⟨some (supplied m),by simp [write,h],by simp⟩
      simpa only [write,h,ite_false] using ih i

theorem active (tasks : List Transfer) (i n : Nat) :
    followsAt tasks i ↔ useBank tasks n i = some (entered n) := by
  rcases storage tasks i with yes|⟨z,all,no⟩
  · exact iff_of_true (fun m => by rw [yes]; rfl) (yes n)
  rw [all]
  refine iff_of_false ?_ (no n)
  intro f
  have a := f 0
  have b := f 1
  rw [all] at a b
  cases a.symm.trans b

theorem recovered (tasks : List Transfer) (n : Nat) :
    Forced inga withHistory (delivered tasks n) n ↔ followsAt tasks 0 := by
  rw [prior_criterion,active tasks 0 n]
  exact ⟨fun h => h.2.2.2,fun p => ⟨rfl,rfl,rfl,p⟩⟩

def broken := [copy 0 1, lost 0, copy 1 2, lost 1]
def restore := broken ++ [copy 2 0]
def imported (n : Nat) := broken ++ [directoryWrite 0 n]

theorem comparison (n : Nat) :
    intact broken n ∧ guide (delivered broken n) = none ∧
    ¬Forced inga guide (delivered broken n) n ∧
    intact (imported n) n ∧ delivered restore n = otto n ∧
    delivered (imported n) n = directory n ∧
    guide (delivered restore n) = guide (delivered (imported n) n) ∧
    Forced inga withHistory (delivered restore n) n ∧
    ¬Forced inga withHistory (delivered (imported n) n) n ∧
    Forced inga guide (delivered (imported n) n) n :=
  ⟨⟨2,rfl⟩,rfl,(directory_contrast n).2.2.2,⟨2,rfl⟩,rfl,rfl,rfl,
    (recovered _ _).mpr (fun _ => rfl),(directory_contrast n).2.1,(directory_contrast n).1⟩

theorem bank_twins (b : Case → Nat → Prop) (a : Anchored inga b) (p : Parity withHistory b) :
    b (delivered restore 53) 53 ∧ b (delivered restore 51) 51 ∧
    ¬b (delivered restore 51) 53 ∧
    (delivered restore 53).core = (delivered restore 51).core ∧ ¬Internal b :=
  twins_after [] trivial b a p

theorem optional :
    ∃ b c, Anchored inga b ∧ Anchored inga c ∧ Parity withHistory b ∧ Parity withHistory c ∧
      (∀ n p, b (delivered (imported n) n) p ↔ n = p) ∧
      (∀ n p, ¬c (delivered (imported n) n) p) := by
  refine ⟨Least inga guide,Least inga withHistory,
    fun p q => ⟨distinguished _ _,fun e => by rw [e]; rfl⟩,
    fun p q => ⟨refine_profile distinguished history _ _,fun e => by rw [e]; rfl⟩,
    fun _ _ eq => least_parity inga guide _ _ (congrArg Prod.fst eq),
    least_parity _ _,fun n p => ⟨fun h => Option.some.inj h,fun e => by rw [e]; rfl⟩,?_⟩
  intro n p e
  have bad : some false = some true := congrArg Prod.snd e
  contradiction

def filtered (acceptParity : Nat) (n : Nat) :=
  if n % 2 = acceptParity then delivered restore n else delivered (imported 53) n

theorem selective :
    guide (filtered 0 53) ≠ guide (filtered 0 54) ∧
    ¬Forced inga withHistory (filtered 0 53) 53 ∧
    guide (filtered 1 53) = guide (filtered 1 54) ∧
    Forced inga withHistory (filtered 1 53) 53 ∧
    ¬Forced inga withHistory (filtered 1 54) 54 := by
  refine ⟨?_,(directory_contrast _).2.1,rfl,(directory_contrast _).2.2.1,?_⟩
  · exact fun h => (by decide : (53 : Nat) ≠ 54) (Option.some.inj h)
  intro h
  have bad : some (supplied 53) = some (entered 54) := ((prior_criterion _ _).mp h).2.2.2
  cases bad

end Exchange

end Philosophy.Arguments.ExtendedMind
end
