module

public import Philosophy.Arguments.Incompleteness.Reconstruction

/-!
# Gödel — Incompleteness

Which purported proofs of consistency supply the achievement that Gödel's final inference rules
out?
-/

@[expose] public section
namespace Philosophy.Arguments.Incompleteness

namespace Comparison

open Reconstruction
abbrev Code := Option Nat
structure Dossier where
  check : Code → Nat → Prop
  proof : Code → Nat → Nat → Prop
-- Binding c ranges over the whole internal domain. some n is the standard numeral n.
def sentence (d : Dossier) := ∀ i c, d.check c i
def below (d : Dossier) (b : Nat) := ∀ n, n < b → ∀ i, d.check (some n) i
def rest (d : Dossier) (b : Nat) := ∀ i c, (∀ n, c = some n → b ≤ n) → d.check c i
def separate (d : Dossier) := ∀ n i, d.check (some n) i
-- Concrete programs for the toy checker.
inductive Program where | constant (k : Nat) | echo
def out : Program → Code → Nat
  | .constant k, _ => k
  | .echo, x => x.getD 0

def verified (d : Dossier) (s : Program) := ∀ i c, d.proof c (out s c) i
def uniform (d : Dossier) := ∃ s, verified d s
def serial (d : Dossier) := sentence d ∨ uniform d
def external (d : Dossier) := ∀ n k, (∀ i, d.proof (some n) k i) → ∀ i, d.check (some n) i
def internal (d : Dossier) (s : Program) := ∀ i c, d.proof c (out s c) i → d.check c i

theorem direct {d : Dossier} (h : sentence d) : sentence d ∧ serial d ∧ separate d :=
  ⟨h,.inl h,fun n i => h i (some n)⟩
theorem sound {d : Dossier} {s : Program} (v : verified d s) (r : internal d s) :
    sentence d ∧ serial d ∧ separate d := direct (fun i c => r i c (v i c))
theorem split {d : Dossier} {b : Nat} (l : below d b) (r : rest d b) :
    sentence d ∧ serial d ∧ separate d := by
  refine direct ?_
  intro i c
  cases c with
  | none => exact r i none (by simp)
  | some n =>
    rcases Nat.lt_or_ge n b with h|h
    · exact l n h i
    · exact r i (some n) (by simpa)
theorem raw (d : Dossier) (s : Program) (h : verified d s) :
    (internal d s ↔ sentence d) ∧ serial d ∧ (external d → separate d) :=
  ⟨⟨fun r => (sound h r).1, fun r i c _ => r i c⟩,
    .inr ⟨s,h⟩,fun r n => r n _ (fun i => h i (some n))⟩

def generous (d : Dossier) := serial d ∨ separate d
def trial (gap : Code → Nat → Prop) (permit : Code → Prop) : Dossier :=
  ⟨gap, fun c k i => k = 0 ∧ permit c ∧ ∀ j, j < i → gap c j⟩

theorem transfers (gap : Code → Nat → Prop) (p : Code → Prop) :
    external (trial gap p) :=
  fun _ _ h i => (h (i+1)).2.2 i (Nat.lt_succ_self i)

def zero : Program := .constant 0
def complete := trial (fun _ _ => True) (fun _ => True)
theorem positive (b : Nat) :
    sentence complete ∧ verified complete zero ∧ internal complete zero ∧
    below complete b ∧ rest complete b ∧ external complete :=
  ⟨fun _ _ => trivial,fun _ _ => ⟨rfl,trivial,fun _ _ => trivial⟩,
   fun _ _ _ => trivial,fun _ _ _ => trivial,fun _ _ _ => trivial, transfers _ _⟩

def partialFile (b : Nat) := trial (fun c _ => c ≠ some b) (fun _ => True)
theorem bounded (b : Nat) :
    below (partialFile b) b ∧ ¬sentence (partialFile b) ∧
    ¬serial (partialFile b) ∧ ¬generous (partialFile b) := by
  have miss : ¬separate (partialFile b) := fun h => h b 0 rfl
  have absent : ¬serial (partialFile b) := by
    rintro (a|⟨_,u⟩)
    · exact miss (direct a).2.2
    · exact miss ((raw _ _ u).2.2 (transfers _ _))
  exact ⟨fun _ h _ e => Nat.ne_of_lt h (Option.some.inj e),
   fun h => absent (.inl h), absent,fun h => h.elim absent miss⟩

open Stages
def valid (c : Code) (i : Nat) := c ≠ none ∨ i = 0
def review : Code → Sentence
  | some _ => constant True
  | none => logic.con
def model (permit : Prop) : Dossier where
  check c i := valid c i → (review c).run i
  proof c k i := valid c i → k = 0 ∧ (c ≠ none ∨ permit) ∧ (earlier (review c)).run i

theorem standard (p : Prop) : external (model p) ∧ separate (model p) ∧
    (∀ n i, (model p).proof (some n) 0 i) :=
  ⟨fun _ _ _ _ _ => trivial,fun _ _ _ => trivial,
   fun _ _ _ => ⟨rfl,.inl (by simp),fun _ _ => trivial⟩⟩

theorem identified (p : Prop) : (sentence (model p) ↔ logic.proves logic.con) ∧
    ¬sentence (model p) := by
  have e : sentence (model p) ↔ logic.proves logic.con := by
    constructor
    · intro h i
      cases i with
      | zero => exact h 0 none (.inr rfl)
      | succ i => exact fun k => k 0 (Nat.zero_lt_succ i)
    · intro h i c _
      cases c with
      | none => exact h i
      | some => trivial
  exact ⟨e,fun a => (second derivability.1 derivability.2.1 derivability.2.2
     consistency_fixed).mpr consistent (e.mp a)⟩

theorem ordinary_only :
    separate (model False) ∧ ¬sentence (model False) ∧
    ¬serial (model False) ∧ generous (model False) := by
  refine ⟨(standard _).2.1,(identified _).2,?_,.inr (standard _).2.1⟩
  rintro (s|⟨_,v⟩)
  · exact (identified _).2 s
  · exact (v 0 none (.inr rfl)).2.1.elim (fun h => h rfl) id

theorem selector :
    verified (model True) zero ∧ external (model True) ∧ ¬sentence (model True) ∧
    serial (model True) ∧ generous (model True) ∧ ¬internal (model True) zero := by
  have v : verified (model True) zero := by
    intro i c h
    refine ⟨rfl,.inr trivial,?_⟩
    cases c with
    | some => exact fun _ _ => trivial
    | none =>
      have e := h.resolve_left (fun n => n rfl)
      subst i
      exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  have a := raw _ _ v
  exact ⟨v,(standard _).1,(identified _).2,a.2.1,.inl a.2.1,
      fun h => (identified _).2 (a.1.mp h)⟩

theorem code_box (i : Nat) (c : Code) (h : valid c i) :
    (∃ k, (model True).proof c k i) ↔ (logic.box (review c)).run i :=
  ⟨fun ⟨_,p⟩ => (p h).2.2, fun e => ⟨0,fun _ => ⟨rfl,.inr trivial,e⟩⟩⟩

theorem fixed_domain (f : Code → Sentence) (d : Dossier)
    (agree : ∀ c i, d.check c i ↔ (f c).run i)
    (certify : ∀ c k i, d.proof c k i → (logic.box (f c)).run i)
    (v : uniform d) : sentence d := by
  obtain ⟨s,h⟩ := v
  intro i c
  apply (agree c i).mpr
  exact certify c (out s c) (i+1) (h _ _) i (Nat.lt_succ_self i)

theorem return_to_step {S : Type} {T : System S} {g : S}
    (d : Dossier) (bridge : sentence d ↔ T.proves T.con)
    (h1 : T.H1) (h2 : T.H2) (h3 : T.H3) (fix : T.Fixed g T.bottom) :
    (sentence d → T.proves g) ∧ (¬sentence d ↔ T.Consistent) :=
  ⟨fun h => T.mp (fixed_entailed h1 h2 h3 fix) (bridge.mp h),
    (not_congr bridge).trans (second h1 h2 h3 fix)⟩

theorem numerals (n i : Nat) :
    ((model True).check (some n) i ↔ ¬Stages.check logic.bottom n) ∧
    (∀ k, (model True).proof (some n) k i ↔ Stages.check (review (some n)) k) := by
  have refute : ¬Stages.check logic.bottom n :=
    fun h => consistent (certificate_valid h)
  refine ⟨⟨fun _ => refute,fun _ _ => trivial⟩, fun k => ?_⟩
  constructor
  · intro h
    exact ⟨(h (.inl (by simp))).1, trivial,fun _ _ => trivial⟩
  · intro h _
    exact ⟨h.1,.inl (by simp),fun _ _ => trivial⟩

end Comparison

end Philosophy.Arguments.Incompleteness
end
