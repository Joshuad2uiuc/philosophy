module

public import Init

/-!
# Medieval obligationes and the order of replies

A possible positum is accepted for argument's sake. A respondent grants
what follows, denies what is incompatible, and otherwise uses the known
truth value. In the reading of Burley in SEP, Medieval Theories of
Obligationes §3, earlier grants and the opposites of earlier correct
denials count towards relevance. In the reading of Swyneshed in §4 only
the positum counts. Both policies record every reply.

Our finite lists model the alternatives compatible with the positum.
Consequence means agreement throughout a nonempty list. The actual
situation determines answers to irrelevant proposals. We set aside doubt,
changing meanings, self-reference and impossible positio.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Obligations

variable {W : Type}

abbrev Claim (W : Type) := W → Bool

inductive Policy where
  | burley | swyneshed

open Policy

/-- True means grant. On a nonempty basis, the only reason to depart
from the known answer is that the basis forces the opposite answer. -/
def reply (actual : W) (basis : List W) (q : Claim W) : Bool :=
  if basis.any (fun w => q w == q actual) then q actual else !(q actual)

theorem reply_as_known_iff (actual : W) (basis : List W) (q : Claim W) :
    reply actual basis q = q actual ↔ ∃ w ∈ basis, q w = q actual := by
  unfold reply
  split <;> simp_all

theorem reply_supported (actual : W) {basis : List W} (live : basis ≠ [])
    (q : Claim W) : ∃ w ∈ basis, q w = reply actual basis q := by
  unfold reply
  split
  · rename_i possible
    simpa using possible
  · rename_i none
    cases basis with
    | nil => contradiction
    | cons x xs =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      have ne : q x ≠ q actual := by
        intro same
        exact none (List.any_eq_true.mpr ⟨x, List.mem_cons_self, by simp [same]⟩)
      cases hx : q x <;> cases ha : q actual <;> simp_all

theorem reply_forced (actual : W) {basis : List W} (live : basis ≠ [])
    {q : Claim W} {b : Bool} (forced : ∀ w ∈ basis, q w = b) :
    reply actual basis q = b := by
  obtain ⟨w, hw, agrees⟩ := reply_supported actual live q
  exact agrees.symm.trans (forced w hw)

structure Record (W : Type) where
  answers : List Bool
  remaining : List W

/-- The original alternatives stay fixed. The current alternatives track
the signed commitments, even for a policy that ignores them when answering. -/
def play (policy : Policy) (actual : W) (original : List W) :
    List W → List (Claim W) → Record W
  | current, [] => ⟨[], current⟩
  | current, q :: qs =>
    let basis := match policy with
      | burley => current
      | swyneshed => original
    let a := reply actual basis q
    let rest := play policy actual original (current.filter fun w => q w == a) qs
    ⟨a :: rest.answers, rest.remaining⟩

/-- Start with all supplied alternatives satisfying the accepted positum. -/
def debate (policy : Policy) (actual : W) (worlds : List W) (p : Claim W)
    (qs : List (Claim W)) : Record W :=
  play policy actual (worlds.filter p) (worlds.filter p) qs

theorem remaining_iff (policy : Policy) (actual : W) (original current : List W)
    (qs : List (Claim W)) (w : W) :
    w ∈ (play policy actual original current qs).remaining ↔
      w ∈ current ∧ qs.map (fun q => q w) = (play policy actual original current qs).answers := by
  induction qs generalizing current with
  | nil => simp [play]
  | cons q qs ih => simp [play, ih, and_assoc]

theorem swyneshed_answers (actual : W) (original current : List W) (qs : List (Claim W)) :
    (play swyneshed actual original current qs).answers = qs.map (reply actual original) := by
  induction qs generalizing current with
  | nil => rfl
  | cons q qs ih => simp [play, ih]

/-- At any fixed basis, asking for the opposite always reverses the answer. -/
theorem reply_opposite (actual : W) (basis : List W) (q : Claim W) :
    reply actual basis (fun x => !(q x)) = !(reply actual basis q) := by
  have same : (fun x => (!(q x)) == !(q actual)) = (fun x => q x == q actual) := by
    funext x
    cases q x <;> cases q actual <;> rfl
  simp only [reply, same]
  split <;> rfl

theorem burley_live (actual : W) (original current : List W) (live : current ≠ [])
    (qs : List (Claim W)) : (play burley actual original current qs).remaining ≠ [] := by
  induction qs generalizing current with
  | nil => exact live
  | cons q qs ih =>
    obtain ⟨x, hx, agrees⟩ := reply_supported actual live q
    apply ih
    have kept : x ∈ current.filter (fun w => q w == reply actual current q) :=
      List.mem_filter.mpr ⟨hx, by simp [agrees]⟩
    intro empty
    simp [empty] at kept

/-- A single situation realizes the positum and every answer, however
many questions were asked. This is a modern consistency formulation. -/
theorem burley_consistent (actual : W) (worlds : List W) (p : Claim W)
    (possible : worlds.filter p ≠ []) (qs : List (Claim W)) :
    ∃ w ∈ worlds, p w = true ∧
      qs.map (fun q => q w) = (debate burley actual worlds p qs).answers := by
  have live := burley_live actual (worlds.filter p) _ possible qs
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨present, record⟩ := (remaining_iff ..).mp hx
  exact ⟨x, (List.mem_filter.mp present).1, (List.mem_filter.mp present).2, record⟩

/-- The disjunction in the Rome example, with the second disjunct left open. -/
def bridge (p q : Claim W) : Claim W := fun w => !(p w) || q w

/-- The preliminary disjunction is actually true. Granting it under the
positum leaves only situations that satisfy the chosen target. -/
theorem bridge_forces (actual : W) (worlds : List W) (p q : Claim W)
    (falseHere : p actual = false) (compatible : ∃ w ∈ worlds, p w = true ∧ q w = true) :
    (debate burley actual worlds p [bridge p q]).answers = [true] ∧
    ∀ w ∈ (debate burley actual worlds p [bridge p q]).remaining, q w = true := by
  obtain ⟨x, hx, hp, hq⟩ := compatible
  have yes : reply actual (worlds.filter p) (bridge p q) = true := by
    have known := (reply_as_known_iff actual (worlds.filter p) (bridge p q)).mpr
      ⟨x, List.mem_filter.mpr ⟨hx, hp⟩, by simp [bridge, falseHere, hq]⟩
    simpa [bridge, falseHere] using known
  refine ⟨by simp [debate, play, yes], ?_⟩
  intro w hw
  simp [debate, play, yes] at hw
  simpa [bridge, hw.2.2] using hw.2.1

/-- If the positum is actually false, one preliminary question is enough
to force any compatible target. Even an arbitrary finite sequence cannot
force an incompatible one. -/
theorem forceable_iff (actual : W) (worlds : List W) (p q : Claim W)
    (possible : worlds.filter p ≠ []) (falseHere : p actual = false) :
    (∃ qs, ∀ w ∈ (debate burley actual worlds p qs).remaining, q w = true) ↔
      ∃ w ∈ worlds, p w = true ∧ q w = true := by
  constructor
  · rintro ⟨qs, forced⟩
    obtain ⟨w, hw, hp, agrees⟩ := burley_consistent actual worlds p possible qs
    exact ⟨w, hw, hp, forced w ((remaining_iff ..).mpr ⟨List.mem_filter.mpr ⟨hw, hp⟩, agrees⟩)⟩
  · intro compatible
    exact ⟨[bridge p q], (bridge_forces actual worlds p q falseHere compatible).2⟩

namespace Rome

/-- Both facts are false in the actual situation. -/
abbrev Situation := Bool × Bool
def actual : Situation := (false, false)
def worlds : List Situation := [(false, false), (false, true), (true, false), (true, true)]
def inRome : Claim Situation := Prod.fst
def bishop : Claim Situation := Prod.snd

/-- SEP disputation D1 and our reversal of the two questions. -/
theorem order_matters :
    let d := bridge inRome bishop
    let run := fun policy => debate policy actual worlds inRome
    (run burley [d, bishop]).answers = [true, true] ∧
    (run burley [bishop, d]).answers = [false, false] ∧
    (run swyneshed [d, bishop]).answers = [true, false] ∧
    (run swyneshed [bishop, d]).answers = [false, true] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Posit the disjunction itself. Both disjuncts are independently possible
and actually false. The respondent's second answer distinguishes the rules. -/
theorem denied_disjuncts :
    let either : Claim Situation := fun w => inRome w || bishop w
    let run := fun policy => debate policy actual worlds either [either, inRome, bishop]
    (run burley).answers = [true, false, true] ∧
    (run burley).remaining = [(false, true)] ∧
    (run swyneshed).answers = [true, false, false] ∧
    (run swyneshed).remaining = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Rome
end Philosophy.Logic.Studies.Obligations
