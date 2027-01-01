module

public import Philosophy.Arguments.FalsePromising.Reconstruction

/-!
# Kant — False promising

Which facts establish a conflict in jointly willing this plan for oneself and as a universal
law?
-/

@[expose] public section
namespace Philosophy.Arguments.FalsePromising

namespace Comparison

open Reconstruction
inductive Version | purpose | joint | comparison
open Version

structure Test (W : Type) where
  universal : W → Prop
  goal : W → Prop
  own : W → Prop
  adopted : Prop
  endorsement : Prop

variable {W : Type}
def privateAim (t : Test W) := ∃ w, ¬t.universal w ∧ t.goal w
def incompatible (t : Test W) := ¬ ∃ w, t.own w ∧ t.universal w
def fails (v : Version) (t : Test W) :=
  match v with
  | purpose => privateAim t ∧ ∀ w, t.universal w → ¬ t.goal w
  | joint => incompatible t
  | comparison => (∃ w, t.own w) ∧ (∃ w, t.universal w) ∧ incompatible t

def full (t : Test W) := ∀ w, t.own w ↔ t.goal w
def bothWilled (t : Test W) := t.adopted ∧ t.endorsement

theorem hinge (t : Test W) (aligned : full t) :
    fails comparison t ↔ fails purpose t ∧ ∃ w, t.universal w := by
  constructor
  · rintro ⟨⟨a,h⟩,law,c⟩
    exact ⟨⟨⟨a,fun u => c ⟨a,h,u⟩,(aligned _).mp h⟩,
      fun b u q => c ⟨b,(aligned _).mpr q,u⟩⟩,law⟩
  rintro ⟨⟨⟨a,_,p⟩,f⟩,law⟩
  exact ⟨⟨a,(aligned _).mpr p⟩,law,fun ⟨b,q,u⟩ => f b u ((aligned _).mp q)⟩

theorem common (v : Version) (t : Test W) (aligned : full t)
    (a : privateAim t) (u : ∃ w, t.universal w) :
    fails v t ↔ incompatible t := by
  have h : fails purpose t ↔ incompatible t := by
    constructor
    · exact fun ⟨_,f⟩ ⟨b,q,i⟩ => f b i ((aligned _).mp q)
    exact fun f => ⟨a,fun w k g => f ⟨w,(aligned _).mpr g,k⟩⟩
  cases v
  · exact h
  · rfl
  rw [hinge t aligned,h,and_iff_left u]

def trial (priorLoan lawLoan : Prop) : Test Bool where
  universal w := w = true
  goal w := if w then lawLoan else priorLoan
  own w := if w then lawLoan else priorLoan
  adopted := True
  endorsement := False

theorem verdict (p u : Prop) (v : Version) :
    fails v (trial p u) ↔ (v = joint ∨ p) ∧ ¬u := by
  cases v <;> simp [fails,trial,privateAim,incompatible,Bool.exists_bool] <;>
    grind

def funded {P E : Type} (m : Market W P) (s : Signal W P E) (w : W) (b : P) :=
  ∃ policy, m.Prudent s policy ∧ m.Loan policy w b

theorem publicity {P E : Type} (m : Market W P) (s : Signal W P E)
    (w : W) (b : P) (p : Prop) (possible : p) (a : m.Public s w)
    (n : m.Recognized s w b) (v : Version) :
    fails v (trial p (funded m s w b)) := by
  rw [verdict]
  exact ⟨.inr possible, fun ⟨pay,h,k⟩ => (m.public_failure s a n).2 pay h k⟩

inductive State | before | law | honest deriving DecidableEq
inductive Person | client | first | second deriving DecidableEq
open State Person
def m : Market State Person where
  need _ _ := true
  promises _ _ := true
  sincere s i := decide (s = honest ∧ i ≠ first ∨ s = before ∧ i = second)
def signal (hidden : Bool) (i : Person) (w : State) :=
  if i = first then !hidden && decide (w = law) else decide (w = law)
def credit (d : Bool) (w : State) := funded m (signal d) w client
theorem baseline :
    ¬ m.Adopt before ∧ m.sincere before client = false ∧
    (∀ d, credit d before) ∧ m.Adopt law ∧
    m.Public (signal false) law ∧ m.Recognized (signal false) law client := by
  refine ⟨fun a => ?_,rfl,?_,?_,?_,fun _ _ _ => rfl⟩
  · cases (a second rfl).2
  · intro d
    exact ⟨_,fun _ _ _ h => h,rfl,second,by decide,honest,rfl,rfl,rfl⟩
  · intro i _
    cases i <;> exact ⟨rfl,rfl⟩
  · intro i w e
    cases i <;> cases w <;> simp [signal] at e <;>
      intro b _ <;> cases b <;> exact ⟨rfl,rfl⟩
def test (d : Bool) := trial (credit d before) (credit d law)
theorem public_result (v : Version) : fails v (test false) :=
  publicity m _ _ _ _ (baseline.2.2.1 false) baseline.2.2.2.2.1 baseline.2.2.2.2.2 v

theorem dissenter (v : Version) :
    m.Adopt law ∧ ¬m.Public (signal true) law ∧
    m.Possible (signal true) first law client ∧
    ¬m.Possible (signal true) second law client ∧
    credit true law ∧ ¬ fails v (test true) := by
  have h : m.Possible (signal true) first law client := ⟨honest,rfl,rfl,rfl⟩
  have r : credit true law := ⟨_,fun _ _ _ k => k, rfl,first,by decide,h⟩
  refine ⟨baseline.2.2.2.1,fun a => baseline.1 (a first before rfl),h,?_,r,
    fun e => ((verdict _ _ _).mp e).2 r⟩
  rintro ⟨w,e,_,q⟩
  cases w <;> simp [signal,m] at e q

def asset (pledged : Bool) : Policy State Person :=
  fun i _ _ => i = first ∧ pledged = true
theorem security (v : Version) :
    m.Loan (asset true) law client ∧ ¬m.Loan (asset false) law client ∧
    ¬m.Prudent (signal false) (asset true) ∧ fails v (test false) := by
  have has : m.Loan (asset true) law client := ⟨rfl,first,by decide,rfl,rfl⟩
  exact ⟨has,fun ⟨_,_,_,_,absurd⟩ => Bool.noConfusion absurd,
    fun p => ((verdict _ _ _).mp (public_result v)).2 ⟨_,p,has⟩,public_result v⟩

def screened (s : State) := credit false s ∧ m.sincere s client = true
theorem ban (v : Version) :
    screened honest ∧ ¬screened before ∧ ¬screened law ∧
    (fails v (trial (screened before) (screened law)) ↔ v = joint) := by
  have s : screened honest :=
    ⟨⟨_,fun _ _ _ h => h,rfl,second,by decide,honest,rfl,rfl,rfl⟩,rfl⟩
  have p : ¬screened before := fun ⟨_,e⟩ => Bool.noConfusion e
  have u : ¬screened law := fun ⟨_,e⟩ => Bool.noConfusion e
  exact ⟨s,p,u,by simp [verdict,p,u]⟩

theorem intention (v : Version) :
    fails v (test false) ∧ incompatible (test false) ∧
    (test false).adopted ∧ ¬bothWilled (test false) :=
  ⟨public_result v,public_result joint,True.intro,fun h => h.2⟩

def short : Test Bool := {test false with own := fun _ => True}
def impossible : Test Bool := {test false with universal := fun _ => False}
theorem attempt :
    m.promises law client = true ∧ fails purpose short ∧
    ¬fails joint short ∧ ¬fails comparison short := by
  have a : ¬incompatible short := fun h => h ⟨true,True.intro,rfl⟩
  exact ⟨rfl,public_result purpose,a,fun h => a h.2.2⟩
theorem no_law :
    fails purpose impossible ∧ fails joint impossible ∧ ¬fails comparison impossible :=
  ⟨⟨⟨false,id,baseline.2.2.1 false⟩,fun _ h => h.elim⟩,
    fun ⟨_,_,h⟩ => h,fun ⟨_,⟨_,h⟩,_⟩ => h⟩

def exceptionWish (insincere : Person → Bool) :=
  insincere client = true ∧ ∀ i, i ≠ client → insincere i = false
theorem exception_agent (v : Version) :
    fails v (test false) ∧
    ((test false).adopted ↔ ∃ p, exceptionWish p) ∧
    ((test false).endorsement ↔ exceptionWish (fun _ => true)) ∧
    ¬bothWilled (test false) := by
  refine ⟨public_result v,⟨fun _ => ⟨fun i => decide (i = client),rfl,?_⟩,fun _ => trivial⟩,
    ⟨fun h => h.elim,fun h => ?_⟩,(intention v).2.2.2⟩
  · intro i h
    simp [h]
  · exact Bool.noConfusion (h.2 first (by decide))

end Comparison

end Philosophy.Arguments.FalsePromising
end
