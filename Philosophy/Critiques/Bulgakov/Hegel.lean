module

public import Philosophy.Critiques.Bulgakov.Judgment

/-!
# Does a common form identify the speaker?

Bulgakov, *The Tragedy of Philosophy*, I.2.B, Russian edition (Nauka,
1993), pp. 359–362, also pp. 517–518. Bulgakov reads the move from
predicates to a concrete subject against Hegel's treatment of the I.

Compare Hegel, *Phenomenology of Spirit* §§101–103, on rival claims of
immediate certainty, and *Science of Logic*, Subjective Logic, “The
Notion in General”, §§1290–1295 in the Hegel by HyperText numbering.
Hegel introduces the comparison as a clarification and explicitly
includes individuality alongside universality. A shared profile alone
tests a restricted reconstruction of his position.

Our two speakers can exchange places. The same expression has a rule
for use on either turn. The tests concern picking out a speaker. They
do not explain the coming to be of a self-conscious subject.
-/

@[expose] public section
namespace Philosophy.Critiques.Bulgakov.Hegel

/-- Two people, each speaking once. The claim may concern a tree or
a house. Either person may utter either claim. -/
structure Utterance where
  opener : Bool
  reply : Bool
  tree : Bool

def speaker (u : Utterance) := if u.reply then !u.opener else u.opener

/-- What is said and when, omitting the assignment of participants. -/
def report (u : Utterance) := (u.tree, u.reply)

/-- Changing the assignment preserves the report and moves the referent
on *every* utterance. Even a rule that ignores correct reference cannot
select a person from this evidence while respecting the exchange. -/
def exchange (u : Utterance) : Utterance := {u with opener := !u.opener}

theorem shared_predicates :
    ¬ Recovers report speaker ∧
    (∀ u, report (exchange u) = report u ∧ speaker (exchange u) = !speaker u) ∧
    ¬ ∃ pick : Bool × Bool → Bool, ∀ u, pick (report (exchange u)) = !pick (report u) := by
  refine ⟨no_recovery ⟨false, false, true⟩ ⟨true, false, true⟩ rfl (by decide), ?_, ?_⟩
  · rintro ⟨o, r, t⟩
    cases r <;> exact ⟨rfl, rfl⟩
  · rintro ⟨pick, h⟩
    have bad : pick (true, false) = !pick (true, false) := h ⟨false, false, true⟩
    cases e : pick (true, false) <;> simp [e] at bad

/-- Both claims are allowed on either turn here. Removing either turn
or assignment destroys recovery even with the descriptive claim retained. -/
theorem situated_speech :
    Recovers (fun u : Utterance => (u.opener, u.reply)) speaker ∧
    ¬ Recovers report speaker ∧
    ¬ Recovers (fun u : Utterance => (u.opener, u.tree)) speaker :=
  ⟨⟨fun x => if x.2 then !x.1 else x.1, fun _ => rfl⟩, shared_predicates.1,
    no_recovery ⟨false, false, true⟩ ⟨false, true, true⟩ rfl (by decide)⟩

/-- Restrict to the order in Hegel's example. The tree claim opens the
exchange and the house claim answers it. The words now tell us the turn. -/
abbrev Scripted := {u : Utterance // u.tree = !u.reply}

theorem fixed_order :
    Recovers (fun u : Scripted => (u.val.opener, u.val.tree)) (fun u => speaker u.val) ∧
    ¬ Recovers (fun u : Scripted => report u.val) (fun u => speaker u.val) ∧
    ¬ Recovers (fun u : Utterance => (u.opener, u.tree)) speaker := by
  refine ⟨⟨fun x => if x.2 then x.1 else !x.1, ?_⟩,
    no_recovery ⟨⟨false, false, true⟩, rfl⟩ ⟨⟨true, false, true⟩, rfl⟩ rfl (by decide),
    situated_speech.2.2⟩
  rintro ⟨⟨o, r, t⟩, h⟩
  change t = !r at h
  subst t
  cases r <;> rfl

inductive Evidence where
  | sight | hearsay
  deriving DecidableEq

structure Report where
  words : Utterance
  basis : Evidence

def treeReport (first : Bool) : Report := ⟨⟨first, false, true⟩, .sight⟩

def houseReport (first : Bool) (basis : Evidence) : Report :=
  ⟨⟨first, true, false⟩, basis⟩

/-- Restrict assessment to the kind of evidence offered. The two actual
appeals in the example are both to seeing. Equal standing follows from
that shared basis even though speaker and content differ. -/
theorem rival_reports (first : Bool) :
    let tree := treeReport first
    let house := houseReport first .sight
    speaker tree.words ≠ speaker house.words ∧ tree.words.tree ≠ house.words.tree ∧
    ∀ admit : Report → Prop, Recovers Report.basis admit → (admit tree ↔ admit house) := by
  intro tree house
  refine ⟨?_, Bool.noConfusion, fun _ h => iff_of_eq (h.agree rfl)⟩
  change first ≠ !first
  cases first <;> decide

/-- Change only the evidence for the reply. An assessment by kind of
evidence can now discriminate. Hearsay is our control case. -/
theorem changed_evidence (first : Bool) :
    ∃ admit : Report → Prop, Recovers Report.basis admit ∧
      admit (treeReport first) ∧ admit (houseReport first .sight) ∧
      ¬ admit (houseReport first .hearsay) :=
  ⟨fun r => r.basis = .sight, ⟨fun b => b = .sight, fun _ => rfl⟩, rfl, rfl, by intro h; cases h⟩

/-- Exactly how far the objection extends to richer descriptions.
Every person can occur as opener, so identification on these occasions
requires separation throughout the population. -/
theorem individuation {A : Type} (profile : Bool → A) :
    Recovers (fun u => profile (speaker u)) speaker ↔
      ∀ x y, profile x = profile y → x = y := by
  constructor
  · intro h x y he
    exact h.agree (x := ⟨x, false, true⟩) (y := ⟨y, false, true⟩) he
  · intro h
    exact (recovery_iff _ _ false).mpr fun _ _ => h _ _

/-- The same two people can both be speakers and differ in a further
respect, for instance who occupies a reserved seat. -/
theorem richer_profile :
    ¬ Recovers (fun u => (fun _ : Bool => true) (speaker u)) speaker ∧
    Recovers (fun u => (true, !(speaker u))) speaker := by
  constructor
  · intro h
    exact Bool.noConfusion (((individuation (fun _ => true)).mp h) false true rfl)
  · apply (individuation (fun x => (true, !x))).mpr
    decide

end Philosophy.Critiques.Bulgakov.Hegel
