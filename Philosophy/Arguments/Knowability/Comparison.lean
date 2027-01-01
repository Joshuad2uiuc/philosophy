module

public import Philosophy.Arguments.Knowability.Reconstruction

/-!
# Fitch — The knowability paradox

Do these assumptions exclude every history accessible from here in which the specified
proposition is known?
-/

@[expose] public section
namespace Philosophy.Arguments.Knowability

namespace Comparison
open Reconstruction

variable {W : Type} (k : Operator W) (p : Assertion W)
abbrev q := deny (k p)
abbrev report := moore k p

def Here (y : W) := k (report k p) y → k p y
def Local (y : W) := k (report k p) y → report k p y
def RightTrue := ∀ z, k (q k p) z → q k p z
def Apart (e : Relation W) (y : W) :=
  k (report k p) y → dia e (k p) y ∧ dia e (k (q k p)) y
def Joint (e : Relation W) (y : W) :=
  k (report k p) y → dia e (both (k p) (k (q k p))) y
def Merge (e r : Relation W) (y : W) :=
  ∀ a b, e y a → e y b → k p a → k (q k p) b →
    ∃ c, r a c ∧ r b c ∧ (k p a → k p c) ∧ (k (q k p) b → k (q k p) c)

theorem first {y : W} (t : Local k p y) (proj : Here k p y) :
    ¬ k (report k p) y :=
  excluded p proj (fun a => (t a).2)
theorem direct {y : W} (t : Local k p y)
    (proj : k (report k p) y → k p y ∧ k (q k p) y) : ¬ k (report k p) y :=
  first k p t (fun a => (proj a).1)

theorem later {e : Relation W} {y : W} (t : RightTrue k p)
    (proj : Joint k p e y) : ¬ k (report k p) y := by
  intro a
  obtain ⟨z,_,kp,kq⟩ := proj a
  exact t z kq kp

theorem pooled {e r : Relation W} {y : W} (t : RightTrue k p)
    (apart : Apart k p e y) (merge : Merge k p e r y) : ¬ k (report k p) y := by
  intro h
  obtain ⟨⟨a,ea,ka⟩,⟨b,eb,kb⟩⟩ := apart h
  obtain ⟨z,_,_,left,right⟩ := merge a b ea eb ka kb
  exact t z (right kb) (left ka)

theorem transfer {d : Relation W} {x : W} (hp : p x) (unknown : ¬ k p x)
    (ban : ∀ y, d x y → ¬ k (report k p) y) :
    Unknowable d k x ∧ ¬ dia d (k (report k p)) x := by
  have impossible' : ¬ dia d (k (report k p)) x := fun ⟨y,r,h⟩ => ban y r h
  exact ⟨⟨report k p,⟨hp,unknown⟩,impossible'⟩,impossible'⟩

theorem printed {d : Relation W} {x : W} (hp : p x) (unknown : ¬ k p x)
    (proj : ∀ y, d x y → Here k p y) (t : ∀ y, d x y → Local k p y) :
    Unknowable d k x :=
  (transfer k p hp unknown (fun y hy => first k p (t y hy) (proj y hy))).1

inductive History where | start | claim | answer | reply | blank deriving DecidableEq
open History

def lamp : Assertion History := fun x => x ≠ blank
def knows (err : Bool) : Operator History := fun a x =>
  match x with
  | claim => a claim ∧ ¬ a answer
  | answer => a answer ∨ (err = true ∧ ∀ z, a z ↔ z ≠ answer)
  | reply => a reply ∧ a blank
  | _ => False

def next : Relation History := fun x y =>
  (x = start ∧ y = claim) ∨ (x = claim ∧ (y = answer ∨ y = reply))

theorem actually (err : Bool) (z : History) :
    knows err lamp z ↔ z = answer := by cases z <;> simp [knows,lamp]

theorem at_candidate (err : Bool) :
    report (knows err) lamp start ∧
    dia next (knows err (report (knows err) lamp)) start ∧
    ¬ next start answer ∧ (∀ x, Local (knows err) lamp x) := by
  have rc : report (knows err) lamp claim := by
    simp [report,moore,both,deny,lamp,knows]
  have na : ¬ report (knows err) lamp answer :=
    fun a => a.2 ((actually err _).mpr rfl)
  have nb : ¬ report (knows err) lamp blank := fun a => a.1 rfl
  refine ⟨?_,⟨claim,.inl ⟨rfl,rfl⟩,rc,na⟩,by simp [next],?_⟩
  · simp [report,moore,both,deny,lamp,knows]
  · intro x h
    cases x
    · contradiction
    · exact rc
    · exact h.elim id (fun a => (nb ((a.2 _).mpr (by decide))).elim)
    · exact h.1
    · contradiction

theorem apart_works :
    (∀ x, Factive (knows false) x) ∧
    Apart (knows false) lamp next claim ∧
    ¬ Joint (knows false) lamp next claim ∧
    dia next (knows false (report (knows false) lamp)) start := by
  have faithful (x : History) : Factive (knows false) x := by
    intro a; cases x <;> simp [knows] <;> grind
  have r : knows false (q (knows false) lamp) reply := by
    simp [knows,q,deny,lamp]
  have c : knows false (report (knows false) lamp) claim := by
    simp [knows,report,moore,both,deny,lamp]
  exact ⟨faithful,fun _ => ⟨⟨answer,.inr ⟨rfl,.inl rfl⟩,(actually false _).mpr rfl⟩,
    ⟨reply,.inr ⟨rfl,.inr rfl⟩,r⟩⟩,fun j => later _ _ (fun x => faithful x _) j c,
    (at_candidate false).2.1⟩

theorem loose :
    Joint (knows true) lamp next claim ∧ ¬ RightTrue (knows true) lamp ∧
    dia next (knows true (report (knows true) lamp)) start := by
  have kq : knows true (q (knows true) lamp) answer :=
    .inr ⟨rfl, fun z => not_congr (actually true z)⟩
  have kp := (actually true answer).mpr rfl
  exact ⟨fun _ => ⟨answer,.inr ⟨rfl,.inl rfl⟩,kp,kq⟩,
    fun bad => bad answer kq kp,(at_candidate true).2.1⟩

def other : Operator History := fun _ _ => False
def seek : Relation History := fun _ y => y = answer
theorem observer :
    report (knows false) lamp start ∧
    dia seek (knows false (moore other lamp)) start ∧
    (∀ y, seek start y → knows false (moore other lamp) y →
      knows false lamp y ∧ knows false (deny (other lamp)) y) ∧
    (∀ y, Factive other y) := by
  refine ⟨(at_candidate false).1,⟨answer,rfl,.inl ⟨by simp [lamp],by simp [deny,other]⟩⟩,?_,
    fun _ _ h => h.elim⟩
  rintro _ rfl _
  exact ⟨.inl (by simp [lamp]),.inl (by simp [deny,other])⟩

theorem discover :
    report (knows false) lamp start ∧ dia seek (knows false lamp) start ∧
    AtTargets seek (knows false) start ∧ Unknowable seek (knows false) start := by
  have reg : AtTargets seek (knows false) start := by
    rintro _ rfl
    refine ⟨apart_works.1 _,fun a b h => ?_⟩
    rcases h with h | h
    · exact ⟨.inl h.1,.inl h.2⟩
    · exact (Bool.noConfusion h.1)
  exact ⟨(at_candidate false).1,⟨answer,rfl,(actually false _).mpr rfl⟩,reg,
    from_ignorance reg ⟨lamp,(at_candidate false).1⟩⟩

-- A proposed knowledge event produces obligations, before checking jointly
-- whether they can be met. Candidate and successors may differ.
structure Derivation (A : Type) where
  here : A
  positive : A → Prop
  negative : A → Prop
  moves : A → A → Prop

variable {A : Type}
def immediate (d : Derivation A) := d.positive d.here ∧ d.negative d.here
def common (d : Derivation A) := ∃ x, d.positive x ∧ d.negative x
def carries (d : Derivation A) (x y : A) := x = y ∨ d.moves x y
def collects (d : Derivation A) :=
  ∃ x y z, d.positive x ∧ d.negative y ∧ carries d x z ∧ carries d y z

theorem sound (d : Derivation W)
    (pos : ∀ x y, d.positive x → carries d x y → k p y)
    (neg : ∀ x y, d.negative x → carries d x y → ¬ k p y)
    (proof : collects d) : False := by
  obtain ⟨x,y,z,a,b,s,t⟩ := proof
  exact neg _ _ b t (pos _ _ a s)

theorem inclusive (d : Derivation A) :
    (immediate d → common d) ∧ (common d → collects d) :=
  ⟨fun h => ⟨d.here,h⟩, fun ⟨x,h⟩ => ⟨x,x,x,h.1,h.2,.inl rfl,.inl rfl⟩⟩

def requirements (x y : History) (pool : Bool) : Derivation History :=
  ⟨claim,fun i => i = x,fun i => i = claim ∨ i = y,
    fun i j => pool = true ∧ (i = answer ∨ i = reply) ∧ j = blank⟩

theorem same_place : immediate (requirements claim claim false) :=
  ⟨rfl,.inl rfl⟩

theorem different_place :
    ¬ immediate (requirements answer answer false) ∧
    common (requirements answer answer false) :=
  ⟨fun h => History.noConfusion h.1,⟨answer,rfl,.inr rfl⟩⟩

theorem after_move :
    ¬ immediate (requirements answer reply true) ∧
    ¬ common (requirements answer reply true) ∧
    collects (requirements answer reply true) ∧
    ¬ collects (requirements answer reply false) := by
  simp [immediate,common,collects,carries,requirements]

theorem consistent :
    report (knows false) lamp start ∧
    (∀ y, seek start y → Here (knows false) lamp y ∧
      Joint (knows false) lamp next y ∧ Apart (knows false) lamp next y ∧
      Merge (knows false) lamp next next y) ∧
    dia seek (knows false lamp) start := by
  refine ⟨discover.1,?_,discover.2.1⟩
  rintro _ rfl
  have h := at_point (discover.2.2.1 answer rfl) lamp
  exact ⟨fun a => (h a).elim,fun a => (h a).elim,fun a => (h a).elim,
    fun _ _ bad => by simp [next] at bad⟩

def rendezvous : Relation History := fun _ y => y = answer
theorem forgets :
    (∀ x, Factive (knows false) x) ∧
    dia next (knows false (report (knows false) lamp)) start ∧
    next claim answer ∧ next claim reply ∧
    knows false lamp answer ∧ knows false (q (knows false) lamp) reply ∧
    rendezvous answer answer ∧ rendezvous reply answer ∧
    (∀ a z, next claim a → knows false lamp a → rendezvous a z → knows false lamp z) ∧
    ¬ q (knows false) lamp answer ∧ ¬ knows false (q (knows false) lamp) answer := by
  have ka := (actually false answer).mpr rfl
  exact ⟨apart_works.1,apart_works.2.2.2,.inr ⟨rfl,.inl rfl⟩,.inr ⟨rfl,.inr rfl⟩,ka,
    by simp [knows,q,deny,lamp],rfl,rfl,fun _ _ _ _ h => h.symm ▸ ka,
    fun h => h ka,fun h => apart_works.1 _ _ h ka⟩

theorem true_enough {y : W} {e r : Relation W} (separated : Apart k p e y)
    (retains : ∀ a b, e y a → e y b → k p a → k (q k p) b →
      ∃ z, r a z ∧ r b z ∧ k p z ∧ q k p z) : ¬ k (report k p) y := by
  intro h
  obtain ⟨⟨a,ea,ka⟩,⟨b,eb,kb⟩⟩ := separated h
  obtain ⟨_,_,_,kp,nkp⟩ := retains a b ea eb ka kb
  exact nkp kp

def harmless : Assertion History := fun x => x ≠ reply
def learn : Operator History := fun a x =>
  match x with
  | claim => a claim ∧ a answer ∧ ¬ a blank ∧ ¬ a reply
  | answer => a answer
  | _ => False

def together (x y : Assertion History) := both (learn x) (learn y)
theorem two_steps :
    both lamp harmless start ∧
    (∀ z, Factive learn z) ∧
    dia next (learn (both lamp harmless)) start ∧
    (∀ z, next start z → learn (both lamp harmless) z → dia next (together lamp harmless) z) ∧
    ¬ dia next (together lamp harmless) start := by
  refine ⟨by simp [both,lamp,harmless],?_,⟨claim,.inl ⟨rfl,rfl⟩,?_⟩,?_,?_⟩
  · intro z a; cases z <;> simp [learn] <;> grind
  · simp [both,learn,lamp,harmless]
  · intro z hz _
    have eq : z = claim := by simpa [next] using hz
    subst z
    exact ⟨answer,.inr ⟨rfl,.inl rfl⟩,by simp [together,both,learn,lamp,harmless]⟩
  · rintro ⟨z,hz,h⟩
    have eq : z = claim := by simpa [next] using hz
    subst z
    exact h.1.2.2.2 (by simp [lamp])

theorem composes {d : Relation W} {x : W} {b : Assertion W}
    (trans : ∀ a c, d x a → d a c → d x c)
    (firstStep : dia d (k (both p b)) x)
    (secondStep : ∀ z, d x z → k (both p b) z → dia d (both (k p) (k b)) z) :
    dia d (both (k p) (k b)) x := by
  obtain ⟨z,hz,kz⟩ := firstStep
  obtain ⟨a,za,ka⟩ := secondStep z hz kz
  exact ⟨a,trans z a hz za,ka⟩

theorem denial_persists {y : W} {e r : Relation W}
    (separated : Apart k p e y) (factive : RightTrue k p)
    (converges : ∀ a b, e y a → e y b → ∃ c, r a c ∧ r b c)
    (keepP : ∀ a c, r a c → k p a → k p c)
    (keepQ : ∀ b c, r b c → q k p b → q k p c) :
    ¬ k (report k p) y := by
  apply true_enough k p (r := r) separated
  intro a b ea eb ka kb
  obtain ⟨c,ac,bc⟩ := converges a b ea eb
  exact ⟨c,ac,bc,keepP _ _ ac ka,keepQ _ _ bc (factive _ kb)⟩

end Comparison

end Philosophy.Arguments.Knowability
end
