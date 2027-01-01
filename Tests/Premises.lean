module

import Philosophy.Arguments.Chamberlain.Readings
import Philosophy.Arguments.Cogito.Descartes
import Philosophy.Arguments.ExternalWorld.Reconstruction
import Philosophy.Arguments.HappinessOfFish
import Philosophy.Arguments.IsOught.Reconstruction
import Philosophy.Arguments.Ontological.ScottKB
import Philosophy.Arguments.TestimonialInjustice.Readings
import Philosophy.Epistemology.Knowledge.Clark

/-!
# When a premise repeats the goal or disappears from a proof

Each test keeps the original statement intact and checks the effect of
changing one condition. See Docs/Premises.md for the questions behind them.
-/

namespace PremiseTests
open Philosophy.Arguments

section
open Cogito.Cartesian Cogito.Cartesian.Tests

-- A thinker is present in the event data even when the proposed domain is empty.
-- The restricted premise holds there. Grounding fails.
private theorem restricted_is_insufficient :
    let d : Domain sig := fun _ _ _ => False
    (∀ w t x, d w t x → Thinks scene w t x → d w t x) ∧
    Thinks scene .waking .now .ada ∧ ¬ Grounded scene Mental d := by
  intro d
  have act : Thinks scene .waking .now .ada :=
    ⟨.affirmation, .inl (.inl rfl), rfl⟩
  exact ⟨restricted_premise scene d, act,
    fun g => (grounded_iff_inclusion scene Mental d).mp g _ _ _ act⟩

end

section
open ExternalWorld.Reconstruction

-- Change only the classification of the objects. The same silent case
-- still witnesses both claims, although the two-hand premise fails.
private theorem silence_without_hands :
    let s := { sample with humanHand := fun _ => False }
    (∀ x, separately s x ∧ combine s x) ∧ ¬ twoHands s .display := by
  intro s
  refine ⟨fun x => readily_silent x True.intro, ?_⟩
  rintro ⟨_, _, _, ⟨_, no⟩, _⟩
  exact no

end

section
open Ontological.ScottKB

-- A1b permits a Godlike candidate outside a nonempty local domain. The
-- uniqueness and flawlessness lemmas alone cannot supply local existence.
private theorem candidate_outside_domain :
    let e : Property Unit Bool := fun x _ => x = true
    let p : Positive Unit Bool := fun q w => q false w
    A1b p ∧ G p false () ∧ (∃ x, e x ()) ∧ ¬ Varying.exAt e (G p) () := by
  intro e p
  have a : A1b p := fun _ _ h => h
  have g : G p false () := fun _ h => h
  refine ⟨a, g, ⟨true, rfl⟩, ?_⟩
  rintro ⟨x, present, other⟩
  have impossible : false = true := (unique_at a g other).trans present
  contradiction

end

section
open HappinessOfFish.Reconstruction HappinessOfFish.Comparison HappinessOfFish.Revision

-- In actual, ease and joy are assigned by exactly the same test.
private theorem fixed_case (b k : Bool) :
    K (see b k) (fun c => qualifies (actual c)) .play ↔
    K (see b k) (fun c => feels (actual c)) .play := Iff.rfl

-- The pool varies felt joy independently. Each river uses the same fish at
-- every position and fixes security. Under known ease the law is exact here.
private theorem bridge_in_pool {A : Type} (observe : Cause × Bool → A) (z : Cause × Bool)
    (ease : K observe (fun p => qualifies (pool p)) z) :
    K observe (fun p => feels (pool p)) z ↔ K observe (fun p => law (pool p)) z :=
  ⟨fun knows p e _ _ => knows p e, fun knows p e => knows p e 0 ⟨ease p e, rfl⟩⟩

-- The same evidence identifies play while leaving the law unsettled.
private theorem watch_does_not_supply_law :
    K watch (fun p => qualifies (pool p)) (.play, true) ∧
    ¬ K watch (fun p => law (pool p)) (.play, true) :=
  ⟨joy.1, fun h => joy.2.1 ((bridge_in_pool watch _ joy.1).mpr h)⟩

end

section
open Chamberlain.Reconstruction Chamberlain.Boundary

-- loss_window can compare prices without the bound. A sequence of transfers
-- between the two ledgers requires exactly that bound to preserve the roster.
private theorem feasible_season (r gap n k : Nat) :
    Route (ledger r gap n 0) (ledger r gap n k) ↔ k ≤ n := by
  refine ⟨fun path => ?_, season_route r gap n k⟩
  have same := (route_size path).1
  simp [ledger, gate] at same
  omega

end

section
open IsOught.Reconstruction.Barrier

-- limited_general retains the classification in the reading being tested.
private theorem no_classification_needed {U : Type} {R : U → U → Prop} {G C : U → Prop}
    (h : Preserved R G) (blocked : ¬ Exception R G C) : ¬ Entails G C :=
  fun e => blocked (must_meet_exception h e)

-- The remaining hypotheses can hold even when the conclusion is never true.
private theorem unbreakable_case :
    let g : Unit → Prop := fun _ => True
    let c : Unit → Prop := fun _ => False
    Preserved Eq g ∧ ¬ Exception Eq g c ∧ ¬ Breakable Eq c ∧ ¬ Entails g c := by
  intro g c
  have h : Preserved Eq g := preserved_iff.mpr (fun _ _ _ _ => True.intro)
  have blocked : ¬ Exception Eq g c := fun ex => ex () () True.intro rfl
  exact ⟨h, blocked, fun ⟨_, _, impossible, _⟩ => impossible, no_classification_needed h blocked⟩

end

section
open TestimonialInjustice.Exchange

-- The bound on the number of restored reports ensures a real witness.
private theorem realizable_rate (ds : List Bool) (r : Nat) :
    (∃ xs, dueList xs = ds ∧ count (backList xs) = r) ↔ r ≤ ds.length := by
  refine ⟨?_, any_rate ds r⟩
  rintro ⟨xs, rfl, rfl⟩
  simpa [dueList, backList] using size (backList xs)

private theorem impossible_rate :
    (∀ xs, dueList xs = [] → count (backList xs) = 1 → 0 < total xs) ∧
    ¬ (∃ xs, dueList xs = [] ∧ count (backList xs) = 1) := by
  have none := mt (realizable_rate [] 1).mp (by decide)
  exact ⟨fun xs a b => False.elim (none ⟨xs, a, b⟩), none⟩

end

section
open Gettier.Reconstruction Philosophy.Epistemology.Knowledge.Clark

-- The proof of entailment is part of the route constructor. Its truth test
-- for earlier lemmas is independent of the conclusion that was chosen.
private theorem same_grounds {W O : Type} {p q s : Claim W} (w : W) (d : Route W O p)
    (a : Entails p q) (b : Entails p s) (take other : O → Prop) :
    (d.infer a take).TrueLemmas w ↔ (d.infer b other).TrueLemmas w :=
  (grounds_iff w d a take).symm.trans (grounds_iff w d b other)

end
end PremiseTests
