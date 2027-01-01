module

public import Init

/-!
# When do we have a witness?

Kripke semantics for the intuitionistic predicate calculus (IQC), following
Joan Moschovakis, SEP, “Intuitionistic Logic”, §5.1, and Saul Kripke,
*Semantical Analysis of Intuitionistic Logic I* (1965), pp. 101–102.

This is a shallow embedding. A proposition is an upward-closed set of
nodes. A formula with one free variable supplies one such proposition per
individual. Each binder checks that the individual is in the relevant
domain. We can therefore ignore the value of a formula on unavailable
parameters. A nullary claim Q is independent of the variable bound in P.
No object-language equality, proof calculus or completeness theorem is
assumed. The classical case splits used to characterize constant frames
are in the metatheory.

The first example follows the two-node countermodel in §5.1. The fork
is our variation. The last example implements Kripke’s Figure 3.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.ConstructiveQuantifiers

universe u v

structure Frame (W : Type u) (D : Type v) where
  nodes : Nonempty W
  future : W → W → Prop
  refl : ∀ w, future w w
  trans : ∀ {w t u}, future w t → future t u → future w u
  antisymm : ∀ {w t}, future w t → future t w → w = t
  available : W → D → Prop
  inhabited : ∀ w, ∃ x, available w x
  grow : ∀ {w t x}, future w t → available w x → available t x

variable {W : Type u} {D : Type v} {F : Frame W D}

/-- No new individuals along any extension of information. -/
def Constant (F : Frame W D) : Prop :=
  ∀ w t, F.future w t → ∀ x, F.available t x → F.available w x

structure Claim (F : Frame W D) where
  atNode : W → Prop
  persist : ∀ {w t}, F.future w t → atNode w → atNode t

namespace Claim

def conj (A B : Claim F) : Claim F :=
  ⟨fun w => A.atNode w ∧ B.atNode w,
    fun h p => ⟨A.persist h p.1, B.persist h p.2⟩⟩

def disj (A B : Claim F) : Claim F :=
  ⟨fun w => A.atNode w ∨ B.atNode w,
    fun h p => p.imp (A.persist h) (B.persist h)⟩

def imp (A B : Claim F) : Claim F :=
  ⟨fun w => ∀ t, F.future w t → A.atNode t → B.atNode t,
    fun h p t ht => p t (F.trans h ht)⟩

def neg (A : Claim F) : Claim F :=
  ⟨fun w => ∀ t, F.future w t → ¬A.atNode t,
    fun h p t ht => p t (F.trans h ht)⟩

end Claim

/-- A universal must also handle individuals introduced at later stages. -/
def every (P : D → Claim F) : Claim F :=
  ⟨fun w => ∀ t, F.future w t → ∀ x, F.available t x → (P x).atNode t,
    fun h p t ht => p t (F.trans h ht)⟩

/-- Both the individual and its evidence must be available already. -/
def witness (P : D → Claim F) : Claim F :=
  ⟨fun w => ∃ x, F.available w x ∧ (P x).atNode w, by
    rintro w t h ⟨x, hx, px⟩
    exact ⟨x, F.grow h hx, (P x).persist h px⟩⟩

def Valid (A : Claim F) : Prop := ∀ w, A.atNode w

theorem valid_imp (A B : Claim F) :
    Valid (A.imp B) ↔ ∀ w, A.atNode w → B.atNode w :=
  ⟨fun h w => h w w (F.refl w), fun h _ w _ => h w⟩

/-- ∀x ¬P(x) and ¬∃x P(x) agree even when domains grow. -/
theorem all_neg (P : D → Claim F) (w : W) :
    (every fun x => (P x).neg).atNode w ↔ (witness P).neg.atNode w := by
  constructor
  · rintro h t ht ⟨x, hx, px⟩
    exact h t ht x hx t (F.refl t) px
  · intro h t ht x hx s hs px
    exact h s (F.trans ht hs) ⟨x, F.grow hs hx, px⟩

theorem negative_test (P : D → Claim F) (w : W) :
    (every fun x => (P x).neg).neg.atNode w ↔ (witness P).neg.neg.atNode w :=
  ⟨fun h t ht n => h t ht ((all_neg P t).mpr n),
   fun h t ht n => h t ht ((all_neg P t).mp n)⟩

theorem witness_excludes_denial (P : D → Claim F) :
    Valid ((witness P).imp (every fun x => (P x).neg).neg) := by
  apply (valid_imp ..).mpr
  intro w yes t ht no
  exact (all_neg P t).mp no t (F.refl t) ((witness P).persist ht yes)

/-- A fixed candidate suffices if its success cannot be ruled out. -/
theorem fixed_candidate (P : D → Claim F) :
    Valid ((witness fun x => (P x).neg.neg).imp (witness P).neg.neg) := by
  apply (valid_imp ..).mpr
  rintro w ⟨x, hx, nn⟩ t ht no
  exact nn t ht ((all_neg P t).mpr no t (F.refl t) x (F.grow ht hx))

/-- A can be asserted independently of x. This direction only requires
persistence, regardless of changes in the domain. -/
theorem distribute (A : Claim F) (P : D → Claim F) :
    Valid ((A.disj (every P)).imp (every fun x => A.disj (P x))) := by
  apply (valid_imp ..).mpr
  rintro w (a | p) t ht x hx
  · exact .inl (A.persist ht a)
  · exact .inr (p t ht x hx)

/-- The opposite direction is the constant-domain scheme. -/
def shift (A : Claim F) (P : D → Claim F) : Claim F :=
  (every fun x => A.disj (P x)).imp (A.disj (every P))

/-- If A is unforced at w, each current individual has P there. When
there are no new individuals, persistence supplies every later instance. -/
theorem constant_shift (c : Constant F) (A : Claim F) (P : D → Claim F) :
    Valid (shift A P) := by
  apply (valid_imp ..).mpr
  intro w all
  by_cases a : A.atNode w
  · exact .inl a
  · right
    intro t ht x hx
    exact (P x).persist ht ((all w (F.refl w) x (c w t ht x hx)).resolve_left a)

/-- Over all valuations the scheme detects every growth step. At a
fixed w take P to mark the old individuals and A to mark stages from
which w is no longer reachable. A is unforced at w itself. -/
theorem shift_iff (F : Frame W D) :
    (∀ (A : Claim F) (P : D → Claim F), Valid (shift A P)) ↔ Constant F := by
  refine ⟨?_, fun c => constant_shift c⟩
  intro schema w t ht x hx
  let old (y : D) : Claim F := ⟨fun _ => F.available w y, fun _ h => h⟩
  let past : Claim F := ⟨fun s => ¬F.future s w, fun f h g => h (F.trans f g)⟩
  have all : (every fun y => past.disj (old y)).atNode w := by
    intro s _ y hy
    by_cases h : F.available w y
    · exact .inr h
    · exact .inl (fun back => h (F.grow back hy))
  rcases schema past old w w (F.refl w) all with gone | allOld
  · exact False.elim (gone (F.refl w))
  · exact allOld t ht x hx

/-- At the first node only the initial roster is available. The final
node admits every member of D. -/
def twoStages (initial : D → Prop) (h : ∃ x, initial x) : Frame Bool D where
  nodes := ⟨false⟩
  future w t := w = true → t = true
  refl _ := id
  trans f g := g ∘ f
  antisymm := by
    intro w t
    cases w <;> cases t <;> simp
  available w x := initial x ∨ w = true
  inhabited w := h.elim fun x hx => ⟨x, .inl hx⟩
  grow h p := p.imp id h

namespace Delayed

/-- One sample is present from the start. Its test succeeds only at
the second node. This is Moschovakis’s singleton model. -/
def frame : Frame Bool Unit := twoStages (fun _ => True) ⟨(), trivial⟩

def positive (_ : Unit) : Claim frame :=
  ⟨fun t => t = true, fun h p => h p⟩

theorem sample :
    Constant frame ∧
    (every fun x => (positive x).neg).neg.atNode false ∧
    ¬(witness positive).atNode false ∧ (witness positive).atNode true ∧
    ¬Valid ((every fun x => (positive x).neg).neg.imp (witness positive)) := by
  have yes : (witness positive).atNode true := ⟨(), .inl trivial, rfl⟩
  have no : ¬(witness positive).atNode false := by
    rintro ⟨_, _, h⟩
    exact Bool.false_ne_true h
  have later : (every fun x => (positive x).neg).neg.atNode false :=
    (negative_test _ _).mpr fun _ _ deny => deny true (fun _ => rfl) yes
  exact ⟨fun _ _ _ _ _ => .inl trivial, later, no, yes,
    fun h => no (h false false (frame.refl _) later)⟩

end Delayed

namespace Fork

/-- Both applicants are present. Exactly one gets the post at either
terminal node. Neither has been appointed at the root. -/
def frame : Frame (Option Bool) Bool where
  nodes := ⟨none⟩
  future w t := w = none ∨ w = t
  refl _ := .inr rfl
  trans := by
    rintro _ _ _ (e | rfl) h
    · exact .inl e
    · exact h
  antisymm := by
    rintro w t (e | e) (f | f)
    · exact e.trans f.symm
    · exact f.symm
    · exact e
    · exact e
  available _ _ := True
  inhabited _ := ⟨false, trivial⟩
  grow _ := id

def appointed (x : Bool) : Claim frame where
  atNode w := w = some x
  persist := by
    rintro w t (e | rfl) rfl
    · contradiction
    · rfl

/-- Any report of “nobody will be appointed” is refutable. Each named
candidate nevertheless has a branch in which appointment is impossible. -/
theorem split_decision :
    Constant frame ∧
    (witness appointed).neg.neg.atNode none ∧
    ¬(witness fun x => (appointed x).neg.neg).atNode none ∧
    ¬Valid ((witness appointed).neg.neg.imp (witness fun x => (appointed x).neg.neg)) := by
  have eventually : (witness appointed).neg.neg.atNode none := by
    intro t _ no
    cases t with
    | none => exact no (some false) (.inl rfl) ⟨false, trivial, rfl⟩
    | some x => exact no (some x) (.inr rfl) ⟨x, trivial, rfl⟩
  have noName : ¬(witness fun x => (appointed x).neg.neg).atNode none := by
    rintro ⟨x, _, h⟩
    apply h (some (!x)) (.inl rfl)
    rintro t (e | rfl) yes
    · contradiction
    · change some (!x) = some x at yes
      cases x <;> contradiction
  exact ⟨fun _ _ _ _ _ => trivial, eventually, noName,
    fun h => noName (h none none (frame.refl _) eventually)⟩

end Fork

namespace Roster

/-- Kripke’s Figure 3, with the first individual called false and the
new one true. The event of closing registration is Q. Only the first
individual has checked in. -/
def frame : Frame Bool Bool := twoStages (fun x => x = false) ⟨false, rfl⟩

def closed : Claim frame := ⟨fun t => t = true, fun h p => h p⟩
def checked (x : Bool) : Claim frame := ⟨fun _ => x = false, fun _ p => p⟩

/-- At the root every *current* registrant has checked in. At the next
node registration is closed and the newcomer has not checked in. -/
theorem newcomer :
    frame.available false false ∧ ¬frame.available false true ∧
    frame.available true true ∧
    (∀ x, frame.available false x → (checked x).atNode false) ∧
    (every fun x => closed.disj (checked x)).atNode false ∧
    ¬(closed.disj (every checked)).atNode false ∧
    ¬Valid (shift closed checked) := by
  have premise : (every fun x => closed.disj (checked x)).atNode false :=
    fun _ _ _ hx => Or.symm hx
  have fail : ¬(closed.disj (every checked)).atNode false := by
    rintro (early | all)
    · exact Bool.false_ne_true early
    · exact (Ne.symm Bool.false_ne_true) (all true (fun _ => rfl) true (.inr rfl))
  exact ⟨.inl rfl, fun h => h.elim (Ne.symm Bool.false_ne_true) Bool.false_ne_true,
    .inr rfl, fun _ h => h.resolve_right Bool.false_ne_true, premise, fail,
    fun h => fail (h false false (frame.refl _) premise)⟩

/-- Freeze only the domain at its initial value. Registration still
closes later and the same individual still has the check-in record. -/
def frozen : Frame Bool Bool :=
  { frame with
    available := fun _ x => x = false
    inhabited := fun _ => ⟨false, rfl⟩
    grow := fun _ h => h }

def closedAgain : Claim frozen := ⟨closed.atNode, fun h p => h p⟩

def checkedAgain (x : Bool) : Claim frozen :=
  ⟨(checked x).atNode, fun _ h => h⟩

/-- The shifted conclusion now follows from a true premise even before
registration closes. Its universal disjunct must therefore hold. -/
theorem no_newcomer :
    Constant frozen ∧
    (every fun x => closedAgain.disj (checkedAgain x)).atNode false ∧
    ¬closedAgain.atNode false ∧ (every checkedAgain).atNode false ∧
    Valid (shift closedAgain checkedAgain) := by
  have fixed : Constant frozen := fun _ _ _ _ h => h
  have premise : (every fun x => closedAgain.disj (checkedAgain x)).atNode false :=
    fun _ _ _ hx => .inr hx
  have valid := constant_shift fixed closedAgain checkedAgain
  have conclusion := valid false false (frozen.refl _) premise
  exact ⟨fixed, premise, Bool.false_ne_true, conclusion.resolve_left Bool.false_ne_true, valid⟩

end Roster

end Philosophy.Logic.Studies.ConstructiveQuantifiers
end
