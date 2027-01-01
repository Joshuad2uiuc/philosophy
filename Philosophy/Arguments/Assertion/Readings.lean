module

public import Philosophy.Arguments.Assertion.Reconstruction

/-!
# Heidegger — Assertion and practical interpretation

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Assertion

/-!
## Alternative premises

Does direct experience of unsuitable tools establish practical priority?
-/

namespace Alternatives
open Reconstruction Reconstruction.Mode

-- One direct repair at the first unsuitable weight for every limit.
def repairs (B : Basis) : Prop := ∀ n, B handle (edge n false) false
def apprentice : Basis := fun m q b =>
  (m = assertFit ∨ b = false) ∧ ∃ n, q = edge n b

theorem trained : honest apprentice ∧ repairs apprentice := by
  constructor
  · rintro _ _ b ⟨_,n,rfl⟩
    exact edge_right n b
  · exact fun n => ⟨.inr rfl,n,rfl⟩

theorem mismatch :
    priority apprentice assertFit ∧ ¬ grounds apprentice handle := by
  constructor
  · exact (priority_test trained.1 _).mpr
      ⟨fun n _ => ⟨.inl rfl,n,rfl⟩, 0,true, by rintro ⟨h|h,_⟩ <;> cases h⟩
  · intro g
    have h := g (edge 0 true) true ⟨.inl rfl,0,rfl⟩
    obtain ⟨m,⟨ha|hb,_⟩,hm|hf⟩ := (boundary_test trained.1 false _ _ _).mp h <;> grind

theorem stronger {B : Basis} (linked : complete true B assertFit)
    (g : grounds B handle) :
    complete false B handle ∧ ¬ priority B assertFit := by
  have full : complete false B handle := fun q b h =>
    (elimination B handle).mp g assertFit q b (linked q b h)
  exact ⟨full, fun p => p.2.2 full⟩

def twin : Basis := fun _ q b => correct q b

theorem no_asymmetry :
    honest twin ∧ repairs twin ∧ grounds twin handle ∧
    complete true twin assertFit ∧ ¬ priority twin handle := by
  exact ⟨fun _ _ _ h => h, fun n => edge_right n false,
    fun _ _ h => .start h, fun _ _ h => .start h,
    fun p => p.2.2 (fun _ _ h => .start h)⟩

-- Gate action on a report by an actual, independent repair in the same
-- task context. Direct unlinked skills remain usable anywhere.
def applyReport (B : Basis) (q : Job) (b : Bool) :=
  Reach false B handle q b ∨
    (Reach false B assertFit q b ∧ B handle (edge q.limit false) false)

def framer : Basis := fun m q b =>
  correct q b ∧ (m = assertFit ∨ (q = edge 4 false ∧ b = false))

theorem local_test : honest framer ∧ complete false framer assertFit ∧
    applyReport framer framing true ∧ ¬ applyReport framer trim false := by
  have all : complete false framer assertFit := fun _ _ ok => .start ⟨ok,.inl rfl⟩
  refine ⟨fun _ _ _ h => h.1,all,.inr ⟨all _ _ (by simp [correct,framing]),edge_right 4 false,.inr ⟨rfl,rfl⟩⟩,?_⟩
  rintro (act | ⟨_,_,h⟩)
  · obtain ⟨m,p,⟨_,hm|⟨hp,_⟩⟩,cmp,e|e⟩ := normal_form.mp act <;>
      simp_all [edge,trim,comparison]
  · simp [edge,trim] at h
end Alternatives

/-!
## Boundary case

Can two reports from the workshop settle which jobs a hammer will suit without revealing which
skill came first?
-/

namespace Boundary
open Reconstruction Mode

inductive Origin {S : Type} (atBench : S → Prop) (heard : S → S → Prop) : S → Prop where
  | own (x : S) : atBench x → Origin atBench heard x
  | pass {x y : S} : heard x y → Origin atBench heard y → Origin atBench heard x

theorem local_source {S : Type} (work : S → Prop) (heard : S → S → Prop)
    (record : S → Prop) (localRule : ∀ x, record x → work x ∨ ∃ y, heard x y ∧ record y)
    (rank : S → Nat) (prior : ∀ x y, heard x y → rank y < rank x)
    (s : S) (r : record s) : Origin work heard s := by
  have byDate (n : Nat) (x : S) (bound : rank x < n) (h : record x) : Origin work heard x := by
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      rcases localRule x h with own | ⟨y,link,old⟩
      · exact .own x own
      exact .pass link (ih y (Nat.lt_of_lt_of_le (prior x y link) (by omega)) old)
  exact byDate _ _ (Nat.lt_succ_self _) r

theorem hearsay :
    (∀ s : Bool, ∃ y, s ≠ y) ∧
    ¬ Origin (fun _ : Bool => False) (fun s y => s ≠ y) false := by
  constructor
  · intro s
    exact ⟨!s,by cases s <;> decide⟩
  intro h
  generalize eq : false = s at h
  clear eq
  induction h with
  | own _ bad => exact bad
  | pass _ _ ih => exact ih

def account (w limit : Nat) (b : Bool) := correct ⟨w,limit⟩ b

theorem lone_report (l target : Nat) :
    (∀ w, account w l false → account w target false) ↔ target ≤ l := by
  simp [account,correct]
  constructor
  · intro h
    exact Nat.le_of_lt_succ (h (l+1) (by omega))
  intro h w e
  omega

theorem loosen :
    account 3 2 false ∧ account 5 2 false ∧ account 3 4 true ∧ account 5 4 false :=
  by simp [account,correct]

def Reports (B : Basis) (l w v : Nat) :=
  Reach true B assertFit ⟨w,l⟩ false ∧ Reach true B assertFit ⟨v,l+1⟩ true

theorem origins (l w v : Nat) :
    priority workshop handle ∧ priority manual assertFit ∧
    (Reports workshop l w v ↔ Reports manual l w v) :=
  ⟨reversal.1,reversal.2.1,and_congr (reversal.2.2.2 _ _ _) (reversal.2.2.2 _ _ _)⟩

theorem agreement_needed (B : Basis) (hon : honest B) (l w v : Nat)
    (r : Reports B l w v) :
    (w = l+1 ∧ v = l+1) ↔ w ≤ v := by
  have lo := sound hon r.1
  have hi := sound hon r.2
  simp [correct] at lo hi
  omega

theorem return_to_use (B : Basis) (hon : honest B) (l w v : Nat)
    (r : Reports B l w v) (order : w ≤ v) (k : Nat) (b : Bool) :
    Reach true B handle ⟨w,k⟩ b ↔ correct ⟨l+1,k⟩ b := by
  obtain ⟨rflw,rflv⟩ := (agreement_needed B hon l w v r).mpr order
  subst w v
  refine ⟨sound hon,?_⟩
  intro yes
  cases b
  · exact .extend (.follow rfl r.1) (by simp [comparison]; simp [correct] at yes; omega)
  exact .extend (.follow rfl r.2) (by simp [comparison]; simp [correct] at yes; omega)

theorem drift :
    Origin (fun x : Bool => x = true) (fun x y => x = false ∧ y = true) false ∧
    Reports workshop 2 5 3 ∧ ¬ Reach true workshop handle ⟨5,4⟩ true ∧
    Reports workshop 2 3 3 ∧ Reach true workshop handle ⟨3,4⟩ true := by
  refine ⟨.pass ⟨rfl,rfl⟩ (.own true rfl),?_⟩
  simp [Reports,workshop,full_agreement,rich]
def heardPair (l w v : Nat) : Basis := fun m q b =>
  m = assertFit ∧ ((q = ⟨w,l⟩ ∧ b = false) ∨ (q = ⟨v,l+1⟩ ∧ b = true))

theorem two_only (l w v : Nat) (a : account w l false) (c : account v (l+1) true)
    (order : w ≤ v) (k : Nat) (b : Bool) :
    (Reach true (heardPair l w v) handle ⟨w,k⟩ b ↔ correct ⟨l+1,k⟩ b) ∧
    ¬ Reach false (heardPair l w v) handle ⟨w,k⟩ b := by
  have hon : honest (heardPair l w v) := by
    rintro _ _ _ ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact a
    exact c
  have rep : Reports (heardPair l w v) l w v :=
    ⟨.start ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,.start ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩⟩
  refine ⟨return_to_use _ hon _ _ _ rep order k b,?_⟩
  intro h
  obtain ⟨_,_,seed,_,rfl|bad⟩ := normal_form.mp h
  · cases seed.1
  cases bad
end Boundary

/-!
## Related arguments

What licenses moving from a tool’s rejection to an assertion about its physical weight?
-/

namespace Exchange
open Reconstruction
variable {T J : Type}
def fits (w : T → Nat) (l : J → Nat) (t : T) (j : J) :=
  rich ⟨w t,l j⟩
def separates (a : T → J → Bool) (s t : T) : Prop :=
  ∃ j, a s j = true ∧ a t j = false
theorem threshold (w : T → Nat) (l : J → Nat) (s t : T) :
    separates (fits w l) s t ↔ ∃ j, w s ≤ l j ∧ l j < w t := by
  simp [separates,fits,rich,Nat.not_le]
theorem detect_all (l : J → Nat) :
    (∀ s t : Nat, separates (fits id l) s t ↔ s < t) ↔
    ∀ n, ∃ j, l j = n := by
  simp only [threshold,id_eq]
  constructor
  · intro all n
    obtain ⟨j,p,q⟩ := (all n (n+1)).mpr (by omega)
    exact ⟨j,by omega⟩
  · intro h s t
    obtain ⟨j,e⟩ := h s
    exact ⟨by rintro ⟨_,a,b⟩; omega, fun d => ⟨j,by omega,by omega⟩⟩
theorem sparse :
    (∀ n, n ≠ 2 → fits id id 2 n = fits id id 3 n) ∧
    ¬ ∃ f : Nat → Bool, ∀ q, correct q (f q.weight) := by
  refine ⟨?_,context.2.2⟩
  intro n ne
  simp [fits,rich]
  omega

def nested (a : T → J → Bool) : Prop :=
  ∀ s t, separates a s t → ¬ separates a t s
theorem necessary (a : T → J → Bool) (w : T → Nat) (l : J → Nat)
    (h : a = fits w l) : nested a := by
  subst a
  intro s t st ts
  obtain ⟨_,p,q⟩ := (threshold _ _ _ _).mp st
  obtain ⟨_,u,v⟩ := (threshold _ _ _ _).mp ts
  omega
open Classical in
noncomputable def count (p : J → Prop) : List J → Nat
  | [] => 0
  | j::js => (if p j then 1 else 0) + count p js

theorem inc (p q : J → Prop) (sub : ∀ j, p j → q j) (js : List J) :
    count p js ≤ count q js := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    simp only [count]
    have := sub j
    split <;> split <;> first | omega | grind

theorem inc_strict (p q : J → Prop) (sub : ∀ j, p j → q j) (js : List J) (k : J)
    (mem : k ∈ js) (pk : ¬p k) (qk : q k) : count p js < count q js := by
  induction js with
  | nil => cases mem
  | cons j js ih =>
    simp only [count]
    rcases List.mem_cons.mp mem with e|m
    · subst j
      simp only [ite_eq_right pk,ite_eq_left qk]
      have := inc p q sub js
      omega
    · have := ih m
      have sj := sub j
      split <;> split <;> first | omega | grind

def excludes (a : T → J → Bool) (j k : J) : Prop :=
  ∃ t, a t j = true ∧ a t k = false
theorem represent (a : T → J → Bool) (js : List J) (all : ∀ j, j ∈ js) :
    (∃ w l, a = fits w l) ↔ nested a := by
  constructor
  · rintro ⟨w,l,h⟩
    exact necessary a w l h
  intro n
  refine ⟨fun t => count (fun j => a t j = false) js,
    fun j => count (excludes a j) js,?_⟩
  funext t j
  simp only [fits,rich]
  cases e : a t j with
  | true =>
    have sub : ∀ k, a t k = false → excludes a j k := fun k h => ⟨t,e,h⟩
    exact (decide_eq_true (inc _ _ sub js)).symm
  | false =>
    have sub : ∀ k, excludes a j k → a t k = false := by
      rintro k ⟨s,u,v⟩
      cases hk : a t k
      · rfl
      exact False.elim (n s t ⟨j,u,e⟩ ⟨k,hk,v⟩)
    have neg : ¬excludes a j j := by rintro ⟨s,u,v⟩; cases u.symm.trans v
    exact (decide_eq_false (Nat.not_le.mpr (inc_strict _ _ sub js j (all j) neg e))).symm

def mass (t : Bool) : Nat := if t then 4 else 2
def interval (t j : Bool) :=
  decide ((if j then 3 else 1) ≤ mass t ∧ mass t ≤ (if j then 5 else 2))
theorem light : ¬ ∃ w l, interval = fits w l := by
  rintro ⟨w,l,h⟩
  exact necessary _ _ _ h false true ⟨false,rfl,rfl⟩ ⟨true,rfl,rfl⟩
def grip (t j : Bool) := fits mass (fun _ => 4) t j && (t || j)
theorem misleading : nested grip ∧ separates grip true false ∧ mass false < mass true := by
  refine ⟨necessary _ (fun t => if t then 1 else 2) (fun j => if j then 2 else 1) ?_,
    ⟨false,rfl,rfl⟩,by decide⟩
  funext t j
  cases t <;> cases j <;> rfl
theorem benchmark (w : T → Nat) (l : J → Nat) (j : J) (b : T) :
    (∀ t, fits w l t j = true ↔ w t ≤ w b) ↔
    fits w l b j = true ∧ ∀ t, fits w l t j = true → w t ≤ w b := by
  simp only [fits,rich, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(h b).mpr (Nat.le_refl _),fun t => (h t).mp⟩
  · rintro ⟨a,h⟩ t
    exact ⟨h t,fun e => Nat.le_trans e a⟩
theorem easy : fits mass (fun _ => 4) false () = true ∧
    fits mass (fun _ => 4) true () = true ∧ ¬ mass true ≤ mass false := by
  exact ⟨rfl,rfl,by decide⟩

open Mode
def orders (B : Basis) (s t : Nat) : Prop :=
  ∃ j, Reach true B handle ⟨s,j⟩ true ∧ Reach true B handle ⟨t,j⟩ false
theorem recover (source : Bool → Mode) (s t : Nat) :
    orders (lesson source) s t ↔ s < t := by
  rw [← (detect_all id).mpr (fun n => ⟨n,rfl⟩) s t]
  simp only [orders,full_agreement,separates,fits,id_eq]
theorem both :
    priority workshop handle ∧ priority manual assertFit ∧ ¬priority manual handle ∧
    ∀ s t, (orders workshop s t ↔ s < t) ∧ (orders manual s t ↔ s < t) :=
  ⟨reversal.1,reversal.2.1,reversal.2.2.1,fun s t => ⟨recover _ s t,recover _ s t⟩⟩
end Exchange

end Philosophy.Arguments.Assertion
end
