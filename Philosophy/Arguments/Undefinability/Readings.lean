module

public import Philosophy.Arguments.Undefinability.Reconstruction

/-!
# Tarski — The undefinability of truth

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Undefinability

/-!
## Alternative premises

Can infinitely many uniform errors express different truth conditions?
-/

namespace Alternatives
open Reconstruction Reconstruction.Term Reconstruction.Form

def miss (p q : Form) := ∀ r : Library,
  ¬(sat r (push (code q) empty) p ↔ sat r empty q)

def reject := equal (num 0) (num 1)

theorem constant : Legal 1 1 reject ∧ (∃ q, Legal 1 0 q ∧ miss reject q) ∧
    ∀ q, miss reject q → ∀ r, sat r empty q := by
  refine ⟨⟨trivial,trivial⟩, ⟨equal (num 0) (num 0),⟨trivial,trivial⟩,?_⟩,?_⟩
  · intro r h
    exact Nat.zero_ne_one (h.mpr rfl)
  · intro q bad r
    exact Classical.byContradiction fun h =>
      bad r ⟨fun e => False.elim (Nat.zero_ne_one e), fun t => False.elim (h t)⟩

def body (i : Nat) := conj (equal (num i) (num i)) (neg (truthAt 0))
def sentence (i : Nat) := fixedPoint (body i)

theorem distinct (i j : Nat) (h : code (sentence i) = code (sentence j)) : i = j := by
  have e := injective h
  simp only [sentence,fixedPoint,close,template,body,Form.ex.injEq,Form.conj.injEq,
    Form.equal.injEq,Term.num.injEq] at e
  exact e.2.2.1.1

theorem profile (i : Nat) : Legal 1 0 (sentence i) ∧ miss (truthAt 0) (sentence i) ∧
    ∀ r : Library, sat r empty (sentence i) ↔ ¬r 0 (code (sentence i)) := by
  have ok : Legal 1 1 (body i) := ⟨⟨trivial,trivial⟩,(hierarchy 0).1⟩
  have d (r : Library) : sat r empty (sentence i) ↔ ¬r 0 (code (sentence i)) :=
    (diagonal r empty ok).trans ⟨fun t => t.2, fun t => ⟨rfl,t⟩⟩
  exact ⟨well_formed ok, fun r h => iff_not_self (h.trans (d r)), d⟩

theorem independent (pattern : Nat → Prop) :
    ∃ r : Library, ∀ i, sat r empty (sentence i) ↔ pattern i := by
  refine ⟨fun _ c => ∃ j, code (sentence j) = c ∧ ¬pattern j, ?_⟩
  intro i
  rw [(profile i).2.2]
  constructor
  · intro h
    exact Classical.byContradiction fun bad => h ⟨i,rfl,bad⟩
  · rintro p ⟨j,eq,n⟩
    exact n ((distinct i j eq.symm) ▸ p)

theorem restored (i : Nat) :
    sat (levels 2) (push (code (sentence i)) empty) (truthAt 1) ↔
    sat (levels 2) empty (sentence i) :=
  (hierarchy 1).2.1 _ (profile i).1

theorem canonical (i : Nat) : sat unionModel empty (sentence i) := by
  have outside : ¬Legal 0 0 (sentence i) :=
    fun h => (profile i).2.1 unionModel (union_correct 0 _ h)
  apply ((profile i).2.2 unionModel).mpr
  unfold unionModel
  simp only [levels, ↓reduceIte]
  rintro ⟨q,legal,e,_⟩
  exact outside (injective e ▸ legal)

end Alternatives

/-!
## Boundary case

Can a lower truth predicate change its answers outside its language without disturbing a higher
truth predicate?
-/

namespace Boundary
open Reconstruction Reconstruction.Form Reconstruction.Term
def domain (n x : Nat) := ∃ q, Legal n 0 q ∧ code q = x
def supported (r : Library) (n : Nat) := ∀ x, r n x → domain n x

-- Preserve the entire lower interpretation and vary just one predicate.
def extend (r : Library) (n : Nat) (outside : Nat → Prop) : Library := fun k x =>
  if k = n then
    (∃ q, Legal n 0 q ∧ code q = x ∧ sat r empty q) ∨ (¬domain n x ∧ outside x)
  else r k x

variable {n d : Nat} {p : Form}

theorem stable_below (r : Library) (w : Nat → Prop) (l : Legal n d p) (env : Env) :
    sat (extend r n w) env p ↔ sat r env p := by
  apply agreement l (fun _ _ => rfl)
  intro k hk x
  simp only [extend,ite_eq_right (Nat.ne_of_lt hk)]

theorem lower (r : Library) (n : Nat) (w : Nat → Prop) :
    Correct (extend r n w) n (truthAt n) ∧
    ¬Correct (extend r n w) (n+1) (truthAt n) := by
  refine ⟨?_,undefinable _ (hierarchy n).1⟩
  intro q legal
  rw [stable_below r w legal]
  change extend r n w n (code q) ↔ _
  simp only [extend,ite_true]
  constructor
  · rintro (⟨t,_,e,h⟩ | ⟨none,_⟩)
    · exact injective e ▸ h
    · exact False.elim (none ⟨q,legal,rfl⟩)
  · exact fun h => .inl ⟨q,legal,rfl,h⟩

theorem off (r : Library) (w : Nat → Prop) (x : Nat) (h : ¬domain n x) :
    extend r n w n x ↔ w x := by
  simp only [extend,ite_true]
  exact ⟨fun e => e.elim (fun ⟨q,l,c,_⟩ => False.elim (h ⟨q,l,c⟩)) And.right,
    fun hw => .inr ⟨h,hw⟩⟩

theorem range_rule (r : Library) (n : Nat) (ok : Correct r n (truthAt n)) :
    supported r n ↔ ∀ x, r n x ↔ ∃ q, Legal n 0 q ∧ code q = x ∧ sat r empty q := by
  constructor
  · intro h x
    constructor
    · intro yes
      obtain ⟨q,l,rfl⟩ := h x yes
      exact ⟨q,l,rfl,(ok q l).mp yes⟩
    · rintro ⟨q,l,rfl,holds⟩
      exact (ok q l).mpr holds
  · intro h x yes
    obtain ⟨q,l,e,_⟩ := (h x).mp yes
    exact ⟨q,l,e⟩

def body (n i : Nat) := conj (equal (num i) (num i)) (neg (truthAt n))
def sentence (n i : Nat) := fixedPoint (body n i)
def tag (n i : Nat) := code (sentence n i)

theorem tags (n i j : Nat) (h : tag n i = tag n j) : i = j := by
  have e := injective h
  simp only [sentence,fixedPoint,close,template,body,Form.ex.injEq,Form.conj.injEq,
    Form.equal.injEq,Term.num.injEq] at e
  exact e.2.2.1.1

theorem inverted (n i : Nat) :
    Legal (n+1) 0 (sentence n i) ∧ ¬domain n (tag n i) ∧
    ∀ r : Library, sat r empty (sentence n i) ↔ ¬r n (tag n i) := by
  have ok : Legal (n+1) 1 (body n i) := ⟨⟨trivial,trivial⟩,(hierarchy n).1⟩
  have inv (r : Library) : sat r empty (sentence n i) ↔ ¬r n (tag n i) :=
    (diagonal r empty ok).trans ⟨fun t => t.2,fun t => ⟨rfl,t⟩⟩
  refine ⟨well_formed ok,?_,inv⟩
  rintro ⟨q,l,e⟩
  have le : Legal n 0 (sentence n i) := injective e ▸ l
  exact iff_not_self ((union_correct n _ le).trans (inv unionModel))

def clipped (r : Library) (n : Nat) : Library := fun k x =>
  if k = n then r k x ∧ domain n x else r k x

theorem intersection (r : Library) (n : Nat) (ok : Correct r n (truthAt n)) :
    Correct (clipped r n) n (truthAt n) ∧ supported (clipped r n) n ∧
    (∀ i, sat (clipped r n) empty (sentence n i)) := by
  have sup : supported (clipped r n) n := by
    intro x
    simp only [clipped,ite_true]
    exact And.right
  refine ⟨?_,sup,fun i => ((inverted n i).2.2 _).mpr
    (fun yes => (inverted n i).2.1 (sup _ yes))⟩
  intro q h
  have fix : sat (clipped r n) empty q ↔ sat r empty q := by
    apply agreement h (fun _ _ => rfl)
    intro k hk x
    simp only [clipped,ite_eq_right (Nat.ne_of_lt hk)]
  rw [fix, ←ok q h]
  change clipped r n n (code q) ↔ r n (code q)
  simp only [clipped,ite_true]
  exact ⟨And.left,fun t => ⟨t,q,h,rfl⟩⟩

def split (n : Nat) := extend unionModel n (fun x => x = tag n 0)

theorem protected_codes (n : Nat) :
    Correct (split n) n (truthAt n) ∧
    split n n (code arithmeticFact) ∧ ¬split n n (code (neg arithmeticFact)) ∧
    split n n (tag n 0) ∧ ¬split n n (tag n 1) ∧
    ¬sat (split n) empty (sentence n 0) ∧ sat (split n) empty (sentence n 1) := by
  have ok : Correct (split n) n (truthAt n) := (lower _ _ _).1
  have legal : Legal n 0 arithmeticFact := ⟨⟨trivial,trivial⟩,trivial⟩
  have yes : split n n (tag n 0) := (off _ _ _ (inverted n 0).2.1).mpr rfl
  have no : ¬split n n (tag n 1) := fun h =>
    (by decide : 1 ≠ (0:Nat)) (tags n 1 0 ((off unionModel (fun x => x = tag n 0) _
      (inverted n 1).2.1).mp h))
  exact ⟨ok,(ok _ legal).mpr rfl,fun h => (ok (neg arithmeticFact) legal).mp h rfl,
    yes,no,fun h => ((inverted n 0).2.2 _).mp h yes,((inverted n 1).2.2 _).mpr no⟩

theorem frozen_upper (n : Nat) (w : Nat → Prop) :
    Correct (extend unionModel n w) (n+1) (truthAt (n+1)) ↔
      supported (extend unionModel n w) n := by
  let r := extend unionModel n w
  have unchanged (x : Nat) : r (n+1) x ↔ unionModel (n+1) x := by
    simp [r,extend]
  constructor
  · intro high x yes
    let asks := pred n (num x)
    have legal : Legal (n+1) 0 asks := ⟨Nat.lt_succ_self n,trivial⟩
    have orig : unionModel n x :=
      (union_correct _ _ legal).mp ((unchanged _).mp ((high _ legal).mpr yes))
    unfold unionModel at orig
    simp only [levels,ite_true] at orig
    obtain ⟨p,h,e,_⟩ := orig
    exact ⟨p,h,e⟩
  · intro support q h
    have equal : sat unionModel empty q ↔ sat r empty q := by
      apply agreement h (fun _ _ => rfl)
      intro k hk x
      by_cases e : k = n
      · subst k
        have hr := (range_rule r n (lower _ _ _).1).mp support x
        rw [hr]
        unfold unionModel
        simp only [levels,ite_true]
        refine exists_congr (fun a => ?_)
        constructor
        · rintro ⟨l,eq,truth⟩
          exact ⟨l,eq,(stable_below _ w l _).mpr ((same_meaning l _).mp truth)⟩
        · rintro ⟨l,eq,truth⟩
          exact ⟨l,eq,(same_meaning l _).mpr ((stable_below _ w l _).mp truth)⟩
      · simp only [r,extend,ite_eq_right e]
    exact (unchanged _).trans ((union_correct _ _ h).trans equal)

theorem rebuild (n : Nat) :
    ¬Correct (split n) (n+1) (truthAt (n+1)) ∧
    Correct (extend (split n) (n+1) (fun _ => False)) (n+1) (truthAt (n+1)) ∧
    ¬Correct (extend (split n) (n+1) (fun _ => False)) (n+2) (truthAt (n+1)) := by
  refine ⟨?_,lower _ _ _⟩
  intro h
  exact (inverted n 0).2.1 ((frozen_upper n (fun x => x = tag n 0)).mp h _
    (protected_codes n).2.2.2.1)
end Boundary

/-!
## Related arguments

Why does the self-denying sentence become a true omission when proof replaces truth, and how
far can consistency take that argument?
-/

namespace Exchange

open Reconstruction Reconstruction.Form Reconstruction.Term

abbrev Theory := Form → Prop
def proves (r : Library) (p q : Form) := sat r (push (code q) empty) p
def sound (r : Library) (n : Nat) (T : Theory) :=
  ∀ q, Legal n 0 q → T q → sat r empty q
def consistent (n : Nat) (T : Theory) :=
  ∀ q, Legal n 0 q → ¬(T q ∧ T (neg q))
def exactTest (r : Library) (n : Nat) (p : Form) (T : Theory) :=
  ∀ q, Legal n 0 q → (proves r p q ↔ T q)

variable {r : Library} {T : Theory} {p : Form} {n : Nat}

theorem restraint (s : sound r n T) : consistent n T :=
  fun q l h => s _ (show Legal n 0 (neg q) from l) h.2 (s q l h.1)

theorem tarski (l : Legal n 1 p) (test : exactTest r n p T) (s : sound r n T) :
    ¬(∀ q, Legal n 0 q → sat r empty q → T q) := by
  intro all
  apply undefinable r l
  exact fun q h => (test q h).trans ⟨s q h,all q h⟩

def challenge (p : Form) := fixedPoint (neg p)

theorem diagonal_test (l : Legal n 1 p) (test : exactTest r n p T) :
    Legal n 0 (challenge p) ∧ (sat r empty (challenge p) ↔ ¬T (challenge p)) := by
  have e : Legal n 1 (neg p) := l
  exact ⟨well_formed e,(diagonal r empty e).trans
    (not_congr (test _ (well_formed e)))⟩

theorem independent (l : Legal n 1 p) (test : exactTest r n p T) (s : sound r n T) :
    sat r empty (challenge p) ∧ ¬T (challenge p) ∧ ¬T (neg (challenge p)) := by
  obtain ⟨ok,d⟩ := diagonal_test l test
  have no : ¬T (challenge p) := fun x => d.mp (s _ ok x) x
  exact ⟨d.mpr no,no,fun x => s _ (show Legal n 0 (neg (challenge p)) from ok) x (d.mpr no)⟩

def claim (a : Form) := Form.pred 0 (num (code a))
abbrev probe := truthAt 0
abbrev D := challenge probe
def check (T : Theory) := ∀ q, T q → T (claim q)
def registry (T : Theory) : Library := fun _ i => ∃ q, code q = i ∧ T q

theorem listed (T : Theory) : exactTest (registry T) 1 probe T := by
  intro q _
  exact ⟨fun ⟨u,e,h⟩ => injective e ▸ h,fun h => ⟨q,rfl,h⟩⟩

theorem legal : Legal 1 1 probe := (hierarchy 0).1

def implies (p q : Form) := neg (conj p (neg q))

inductive Accepted : Theory
| lower {q} : Legal 0 0 q → sat (levels 0) empty q → Accepted q
| certify {q} : Accepted q → Accepted (claim q)
| mp {p q} : Accepted (implies p q) → Accepted p → Accepted q

theorem detachment {q : Form} (ok : sat r empty (implies p q))
    (a : sat r empty p) : sat r empty q :=
  Classical.byContradiction (fun no => ok ⟨a,no⟩)

theorem base_agreement (s : Library) {q : Form} (ok : Legal 0 0 q) :
    sat (levels 0) empty q ↔ sat s empty q :=
  agreement ok (fun _ _ => rfl) (fun _ h => (Nat.not_lt_zero _ h).elim)

theorem model {q : Form} (h : Accepted q) : sat (registry Accepted) empty q := by
  induction h with
  | lower ok t => exact (base_agreement _ ok).mp t
  | certify a _ => exact ⟨_,rfl,a⟩
  | mp _ _ ih jh => exact detachment ih jh

theorem works : sound (registry Accepted) 1 Accepted ∧ check Accepted ∧
    Correct (registry Accepted) 0 probe :=
  ⟨fun _ _ h => model h, fun _ h => .certify h,fun q ok =>
    (listed _ q (lift_level ok (by decide) (by decide))).trans
      ⟨model,fun a => .lower ok ((base_agreement _ ok).mpr a)⟩⟩

def identityFact (i : Nat) := equal (num i) (num i)

theorem extra (i : Nat) :
    Legal 1 0 (claim (identityFact i)) ∧ ¬Legal 0 0 (claim (identityFact i)) ∧
    Accepted (claim (identityFact i)) ∧
    sat (registry Accepted) empty D ∧ ¬Accepted D ∧ ¬Accepted (neg D) := by
  refine ⟨⟨Nat.zero_lt_succ _,trivial⟩,fun h => Nat.not_lt_zero _ h.1,
    .certify (.lower ⟨trivial,trivial⟩ rfl),independent legal (listed _) works.1⟩

def reports (T : Theory) :=
  (T D → T (neg (claim D))) ∧ (T (neg D) → T (claim D))

theorem first_half (c : consistent 1 T) (a : check T) (u : reports T) : ¬T D :=
  fun d => c (claim D) ⟨Nat.zero_lt_succ _,trivial⟩ ⟨a _ d,u.1 d⟩

theorem second_half (c : consistent 1 T) (a : check T) (u : reports T)
    (reflects : T (claim D) → T D) : ¬T (neg D) :=
  fun n => first_half c a u (reflects (u.2 n))

def alt (b : Prop) : Theory := sat (fun _ _ => b) empty

theorem other (b : Prop) :
    consistent 1 (alt b) ∧ (∀ q, alt b q ∨ alt b (neg q)) ∧
    (∀ p q, alt b (implies p q) → alt b p → alt b q) ∧ reports (alt b) ∧
    ¬sound (registry (alt b)) 1 (alt b) := by
  have diag : alt b D ↔ ¬b :=
    diagonal (fun _ _ => b) empty (show Legal 1 1 (neg probe) from legal)
  refine ⟨fun _ _ h => h.2 h.1,fun q => Classical.em (alt b q),
    fun _ _ => detachment,⟨diag.mp,fun h => Classical.byContradiction (fun no =>
      h (diag.mpr no))⟩,?_⟩
  intro s
  obtain ⟨_,h,k⟩ := independent legal (listed _) s
  exact k h

theorem accepts_d : alt False D ∧ ¬ check (alt False) ∧
    ¬sat (registry (alt False)) empty D := by
  have d : alt False D :=
    (diagonal (fun _ _ => False) empty (show Legal 1 1 (neg probe) from legal)).mpr id
  exact ⟨d,fun h => h D d,fun t => (diagonal_test legal (listed _)).2.mp t d⟩

theorem rejects_d : alt True (neg D) ∧ check (alt True) ∧
    ¬alt True D ∧ alt True (claim D) ∧ ¬ alt True (neg (claim D)) ∧
    sat (registry (alt True)) empty D := by
  have h : ¬alt True D := first_half (other True).1 (fun _ _ => trivial)
    (other True).2.2.2.1
  exact ⟨h,fun _ _ => trivial,h,trivial,fun t => t trivial,
    (diagonal_test legal (listed _)).2.mpr h⟩

theorem second_model {q : Form} (h : Accepted q) : alt True q := by
  induction h with
  | lower ok t => exact (base_agreement _ ok).mp t
  | certify _ _ => trivial
  | mp _ _ ih jh => exact detachment ih jh

theorem reflection :
    (∀ q, Accepted (claim q) → Accepted q) ∧
    sat (registry Accepted) empty (implies (claim D) D) ∧
    ¬Accepted (implies (claim D) D) := by
  refine ⟨?_,fun h => h.2 (extra 0).2.2.2.1,?_⟩
  · intro q a
    obtain ⟨p,e,t⟩ := model a
    exact injective e ▸ t
  · intro a
    exact second_model a ⟨trivial,rejects_d.1⟩

end Exchange

end Philosophy.Arguments.Undefinability
end
