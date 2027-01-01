module

public import Std

/-!
# Arrow — Social choice and impossibility

When a decisive voter is indifferent between two alternatives, may a second voter break the
tie?
-/

@[expose] public section
namespace Philosophy.Arguments.SocialChoice

/-!
Arrow's theorem for a finite electorate and an arbitrary agenda with at least
three alternatives. The pivotal-voter proof follows Geanakoplos's first
proof as developed by Nipkow, §4. Scores only rearrange a small number of
tiers. The underlying ballots need not have a numerical representation.
-/

namespace Reconstruction

universe u v w
variable {A : Type u} {I : Type v} {U : Type w} {t s : Bool}

/-- `ge x y` means that x ranks at least as high as y.
    With ties disallowed this is a linear order. -/
structure Ranking (A : Type u) (ties : Bool) where
  ge : A → A → Prop
  refl : ∀ x, ge x x
  trans : ∀ {x y z}, ge x y → ge y z → ge x z
  total : ∀ x y, ge x y ∨ ge y x
  antisymm : ties = false → ∀ {x y}, ge x y → ge y x → x = y

abbrev Profile (I : Type v) (A : Type u) (t : Bool) := I → Ranking A t
abbrev Rule (I : Type v) (A : Type u) (t s : Bool) := Profile I A t → Ranking A s

def FiniteVoters (I : Type v) : Prop := ∃ voters : List I, ∀ i, i ∈ voters
def Three (A : Type u) : Prop := ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem Three.third (h : Three A) (x y : A) : ∃ z : A, z ≠ x ∧ z ≠ y := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h
  by_cases ha : a ≠ x ∧ a ≠ y
  · exact ⟨a, ha⟩
  by_cases hb : b ≠ x ∧ b ≠ y
  · exact ⟨b, hb⟩
  exact ⟨c, by grind⟩

namespace Ranking

def over (r : Ranking A t) (x y : A) : Prop := ¬ r.ge y x

theorem weak {r : Ranking A t} {x y : A} (h : r.over x y) : r.ge x y :=
  (r.total x y).resolve_right h

theorem asymm {r : Ranking A t} {x y : A} (h : r.over x y) : ¬ r.over y x :=
  fun h' => h' (weak h)

theorem different {r : Ranking A t} {x y : A} (h : r.over x y) : x ≠ y :=
  fun eq => h (eq ▸ r.refl x : r.ge y x)

theorem chain {r : Ranking A t} {x y z : A}
    (h : r.over x y) (k : r.over y z) : r.over x z :=
  fun line => h (r.trans (weak k) line)

theorem weak_iff_not_over (r : Ranking A t) (x y : A) :
    r.ge x y ↔ ¬ r.over y x := by
  classical
  exact ⟨fun h h' => h' h, Classical.byContradiction⟩

/-- Arrange the candidates by score, preserving the old ranking within each tier. -/
def tiers (r : Ranking A t) (score : A → Nat) : Ranking A t where
  ge x y := score y < score x ∨ (score y = score x ∧ r.ge x y)
  refl x := Or.inr ⟨rfl, r.refl x⟩
  trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨hxy, xy⟩
    · exact Or.inl (by omega)
    rcases hyz with hyz | ⟨hyz, yz⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨hyz.trans hxy, r.trans xy yz⟩
  total := by
    intro x y
    by_cases e : score y = score x
    · exact (r.total x y).imp (fun h => Or.inr ⟨e, h⟩) (fun h => Or.inr ⟨e.symm, h⟩)
    exact (Nat.lt_or_gt_of_ne e).imp Or.inl Or.inl
  antisymm := by
    intro strict x y hxy hyx
    rcases hxy with hxy | ⟨hxy, xy⟩
    · omega
    rcases hyx with hyx | ⟨_, yx⟩
    · omega
    exact r.antisymm strict xy yx

theorem higher (r : Ranking A t) {score : A → Nat} {x y : A}
    (h : score y < score x) : (r.tiers score).over x y := by
  intro he
  change score x < score y ∨ score x = score y ∧ r.ge y x at he
  omega

theorem same_tier (r : Ranking A t) {score : A → Nat} {x y : A}
    (h : score x = score y) : (r.tiers score).over x y ↔ r.over x y := by
  simp [over, tiers, h]

def high (r : Ranking A t) (b : A) : Prop := ∀ a, a ≠ b → r.over b a
def low (r : Ranking A t) (b : A) : Prop := ∀ a, a ≠ b → r.over a b
def extreme (r : Ranking A t) (b : A) : Prop := r.high b ∨ r.low b

end Ranking
open Ranking

/-- Agreement includes the distinction between indifference and reversal. -/
def Agree (r : Ranking A t) (q : Ranking A s) (x y : A) : Prop :=
  (r.over x y ↔ q.over x y) ∧ (r.over y x ↔ q.over y x)

theorem Agree.flip {r : Ranking A t} {q : Ranking A s} {x y : A}
    (h : Agree r q x y) : Agree r q y x := h.symm

theorem Agree.of_over {r : Ranking A t} {q : Ranking A s} {x y : A}
    (h : r.over x y) (h' : q.over x y) : Agree r q x y :=
  ⟨iff_of_true h h', iff_of_false (asymm h) (asymm h')⟩

def Pareto (F : Rule I A t s) : Prop :=
  ∀ (P : Profile I A t) x y, (∀ i, (P i).over x y) → (F P).over x y

def IIA (F : Rule I A t s) : Prop :=
  ∀ (P Q : Profile I A t) x y, (∀ i, Agree (P i) (Q i) x y) →
    ((F P).over x y ↔ (F Q).over x y)

def DirectedIIA (F : Rule I A t s) : Prop :=
  ∀ (P Q : Profile I A t) x y, (∀ i, (P i).over x y ↔ (Q i).over x y) →
    ((F P).over x y ↔ (F Q).over x y)

theorem DirectedIIA.ordinary {F : Rule I A t s} (d : DirectedIIA F) : IIA F :=
  fun P Q x y h => d P Q x y fun i => (h i).1

def Dictates (F : Rule I A t s) (i : I) (x y : A) : Prop :=
  ∀ P, (P i).over x y → (F P).over x y

def Dictator (F : Rule I A t s) (i : I) : Prop := ∀ x y, Dictates F i x y

def Exact (F : Rule I A t s) (i : I) : Prop :=
  ∀ P x y, (F P).ge x y ↔ (P i).ge x y

variable {F : Rule I A t s}

/-! ## The extremal lemma (Nipkow, §4.2, Lemma 1) -/

/-- The flat middle case is significant when social ties are allowed. -/
theorem sandwich (three : Three A) {r : Ranking A s} {b : A} (h : ¬ r.extreme b) :
    ∃ a c, a ≠ b ∧ c ≠ b ∧ a ≠ c ∧ r.ge a b ∧ r.ge b c := by
  classical
  have notHigh : ¬ r.high b := fun top => h (Or.inl top)
  have notLow : ¬ r.low b := fun bot => h (Or.inr bot)
  obtain ⟨a, hab, ab⟩ : ∃ a, a ≠ b ∧ r.ge a b := by
    apply Classical.byContradiction
    intro hn
    exact notHigh (fun a ha e => hn ⟨a, ha, e⟩)
  obtain ⟨c, hcb, bc⟩ : ∃ c, c ≠ b ∧ r.ge b c := by
    apply Classical.byContradiction
    intro hn
    exact notLow (fun c hc e => hn ⟨c, hc, e⟩)
  by_cases hac : a = c
  · subst c
    obtain ⟨d, hda, hdb⟩ := three.third a b
    rcases r.total d b with db | bd
    · exact ⟨d, a, hdb, hab, hda, db, bc⟩
    exact ⟨a, d, hab, hdb, Ne.symm hda, ab, bd⟩
  exact ⟨a, c, hab, hcb, hac, ab, bc⟩

/-- Move b to an extreme without changing the ranking among other alternatives. -/
noncomputable def place (r : Ranking A t) (b : A) (up : Prop) : Ranking A t := by
  classical
  exact r.tiers (fun x => if x = b then (if up then 2 else 0) else 1)

theorem place_high {r : Ranking A t} {b : A} {up : Prop} (h : up) : (place r b up).high b := by
  intro x hx
  unfold place
  apply higher
  simp [h, hx]

theorem place_low {r : Ranking A t} {b : A} {up : Prop} (h : ¬ up) : (place r b up).low b := by
  intro x hx
  unfold place
  apply higher
  simp [h, hx]

theorem place_rest {r : Ranking A t} {a b c : A} {up : Prop} (ha : a ≠ b) (hc : c ≠ b) :
    Agree (place r b up) r a c := by
  unfold place
  exact ⟨same_tier r (by simp [ha, hc]), same_tier r (by simp [ha, hc])⟩

theorem place_extreme {r : Ranking A t} {b : A} {up : Prop} : (place r b up).extreme b :=
  (Classical.em up).imp (fun h => place_high h) (fun h => place_low h)

theorem place_agreement {r q : Ranking A t} {a b : A}
    (hr : r.extreme b) (ha : a ≠ b) : Agree r (place q b (r.high b)) b a := by
  rcases hr with top | bot
  · exact Agree.of_over (top a ha) (place_high top a ha)
  have notTop : ¬ r.high b := fun top => asymm (bot a ha) (top a ha)
  exact (Agree.of_over (bot a ha) (place_low notTop a ha)).flip

theorem extremal (three : Three A) (pareto : Pareto F) (iia : IIA F)
    (P : Profile I A t) (b : A) (h : ∀ i, (P i).extreme b) : (F P).extreme b := by
  classical
  apply Classical.byContradiction
  intro he
  obtain ⟨a, c, ha, hc, hac, ab, bc⟩ := sandwich three he
  let R : Profile I A t := fun i => (P i).tiers (fun x => if x = c then 1 else 0)
  let Q : Profile I A t := fun i => place (R i) b ((P i).high b)
  have ab' : (F Q).ge a b :=
    (weak_iff_not_over _ _ _).mpr fun e =>
      ((iia P Q b a (fun i => place_agreement (h i) ha)).mpr e) ab
  have bc' : (F Q).ge b c :=
    (weak_iff_not_over _ _ _).mpr fun e =>
      ((iia P Q c b (fun i => (place_agreement (h i) hc).flip)).mpr e) bc
  have ca : (F Q).over c a := by
    apply pareto
    intro i
    apply (place_rest (r := R i) (up := (P i).high b) hc ha).1.mpr
    apply higher
    simp [hac]
  exact ca ((F Q).trans ab' bc')

/-! ## Pivotal voters (Nipkow, §4.2, Lemma 2 and the final argument) -/

/-- Between P and Q the single voter i moves b from bottom to top.
    The comparisons not involving b stay fixed for that voter as well. -/
def Pivotal (F : Rule I A t s) (i : I) (b : A) : Prop :=
  ∃ P Q : Profile I A t,
    (∀ j, (P j).extreme b) ∧ (P i).low b ∧ (Q i).high b ∧
    (∀ j, j ≠ i → P j = Q j) ∧
    (∀ x y, x ≠ b → y ≠ b → Agree (P i) (Q i) x y) ∧
    (F P).low b ∧ (F Q).high b

noncomputable def flipped (r : Ranking A t) (b : A) (voters : List I) : Profile I A t :=
  fun j => place r b (j ∈ voters)

theorem pivot_on_list (three : Three A) (pareto : Pareto F) (iia : IIA F)
    (r : Ranking A t) (b : A) (voters : List I) (top : (F (flipped r b voters)).high b) :
    ∃ i, Pivotal F i b := by
  classical
  induction voters with
  | nil =>
    obtain ⟨a, ha, _⟩ := three.third b b
    exact False.elim (asymm (top a ha)
      (pareto _ a b fun _ => place_low (by simp) a ha))
  | cons i rest ih =>
    let P : Profile I A t := flipped r b rest
    let Q : Profile I A t := flipped r b (i :: rest)
    by_cases already : (F P).high b
    · exact ih already
    have newVote : i ∉ rest := by
      intro hi
      have eq : P = Q := by
        funext j
        have : (j ∈ rest) = (j ∈ i :: rest) := by
          apply propext
          simp only [List.mem_cons]
          exact ⟨Or.inr, fun e => e.elim (fun ji => ji.symm ▸ hi) id⟩
        exact congrArg (place r b) this
      exact already (eq.symm ▸ (show (F Q).high b from top))
    have extP : ∀ j, (P j).extreme b := fun _ => place_extreme
    have bot : (F P).low b := (extremal three pareto iia P b extP).resolve_left already
    refine ⟨i, P, Q, extP, place_low newVote, place_high (by simp), ?_, ?_, bot, top⟩
    · intro j hji
      exact congrArg (place r b) (propext (by simp [hji]))
    intro x y hx hy
    have e := place_rest (r := r) (up := i ∈ rest) hx hy
    have e' := place_rest (r := r) (up := i ∈ i :: rest) hx hy
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩

theorem pivotal_exists (three : Three A) (finite : FiniteVoters I) (pareto : Pareto F)
    (iia : IIA F) (r : Ranking A t) (b : A) : ∃ i, Pivotal F i b := by
  obtain ⟨voters, cover⟩ := finite
  exact pivot_on_list three pareto iia r b voters
    (fun a ha => pareto _ b a fun j => place_high (cover j) a ha)

/-- A three-tier arrangement suffices. Only a versus c must be preserved. -/
noncomputable def between (r : Ranking A t) (a b : A) : Ranking A t := by
  classical
  exact r.tiers (fun x => if x = a then 2 else if x = b then 1 else 0)

theorem between_left {a b : A} (r : Ranking A t) (ha : a ≠ b) : (between r a b).over a b := by
  unfold between
  apply higher
  simp [Ne.symm ha]

theorem between_right {a b c : A} (r : Ranking A t)
    (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c) : (between r a b).over b c := by
  unfold between
  apply higher
  simp [Ne.symm ha, hc, Ne.symm hac]

theorem pivotal_dictates_except (iia : IIA F) {i : I} {a b c : A}
    (pivot : Pivotal F i b) (ha : a ≠ b) (hc : c ≠ b) : Dictates F i a c := by
  classical
  obtain ⟨P, Q, extP, lowI, highI, same, _, bottom, top⟩ := pivot
  intro R pref
  have hac := different pref
  let S : Profile I A t := fun j =>
    if j = i then between (R j) a b else place (R j) b ((P j).high b)
  have ab : (F S).over a b := by
    apply (iia P S a b ?_).mp (bottom a ha)
    intro j
    by_cases e : j = i
    · subst j
      simp only [S, ite_true]
      exact Agree.of_over (lowI a ha) (between_left _ ha)
    simp only [S, ite_eq_right e]
    exact (place_agreement (extP j) ha).flip
  have bc : (F S).over b c := by
    apply (iia Q S b c ?_).mp (top c hc)
    intro j
    by_cases e : j = i
    · subst j
      simp only [S, ite_true]
      exact Agree.of_over (highI c hc) (between_right _ ha hc hac)
    simp only [S, ite_eq_right e, ← same j e]
    exact place_agreement (extP j) hc
  apply (iia S R a c ?_).mp (chain ab bc)
  intro j
  by_cases e : j = i
  · subst j
    simp only [S, ite_true]
    exact Agree.of_over (chain (between_left _ ha) (between_right _ ha hc hac)) pref
  simp only [S, ite_eq_right e]
  exact place_rest ha hc

theorem pivotal_identity {i j : I} {a b : A} (pivot : Pivotal F i b)
    (ha : a ≠ b) (ab : Dictates F j a b) (ba : Dictates F j b a) : i = j := by
  classical
  obtain ⟨P, Q, extP, _, _, same, _, bottom, top⟩ := pivot
  apply Classical.byContradiction
  intro ij
  rcases extP j with up | down
  · exact asymm (bottom a ha) (ba P (up a ha))
  have eq : P j = Q j := same j (Ne.symm ij)
  exact asymm (top a ha) (ab Q (eq ▸ down a ha))

theorem pivotal_dictator (three : Three A) (finite : FiniteVoters I)
    (pareto : Pareto F) (iia : IIA F) (r : Ranking A t)
    {i : I} {b : A} (pivot : Pivotal F i b) : Dictator F i := by
  intro x y
  obtain ⟨z, hzx, hzy⟩ := three.third x y
  by_cases eq : z = b
  · subst z
    exact pivotal_dictates_except iia pivot (Ne.symm hzx) (Ne.symm hzy)
  obtain ⟨j, pivotJ⟩ := pivotal_exists three finite pareto iia r z
  obtain ⟨a, hab, haz⟩ := three.third b z
  have ij := pivotal_identity pivot hab
    (pivotal_dictates_except iia pivotJ haz (Ne.symm eq))
    (pivotal_dictates_except iia pivotJ (Ne.symm eq) haz)
  subst j
  exact pivotal_dictates_except iia pivotJ (Ne.symm hzx) (Ne.symm hzy)

/-! ## A nonempty unrestricted domain on arbitrary alternative types

Classical choice suffices to construct a linear order. This small argument
also covers infinite agendas without a hidden baseline-ranking assumption.
Grow an initial segment by one fresh element, closing under unions. -/
namespace Construction

def Sub (p q : A → Prop) : Prop := ∀ x, p x → q x

def join (C : (A → Prop) → Prop) : A → Prop := fun x => ∃ r, C r ∧ r x

noncomputable def add (p : A → Prop) : A → Prop := by
  classical
  exact fun x => p x ∨ (if h : ∃ y, ¬ p y then x = Classical.choose h else False)

theorem grow {p : A → Prop} : Sub p (add p) := fun _ h => Or.inl h

inductive Steps (next : (A → Prop) → (A → Prop)) : (A → Prop) → Prop
  | step {p} : Steps next p → Steps next (next p)
  | union {C} : (∀ p, C p → Steps next p) → Steps next (join C)

variable {next : (A → Prop) → (A → Prop)}

def Regular (next : (A → Prop) → (A → Prop)) (p : A → Prop) : Prop :=
  ∀ q, Steps next q → Sub q p → ¬ Sub p q → Sub (next q) p

theorem gap (extendsSet : ∀ {r}, Sub r (next r)) {p : A → Prop} (regular : Regular next p) {q : A → Prop} (hq : Steps next q) :
    Sub q p ∨ Sub (next p) q := by
  classical
  induction hq with
  | @step r hr ih =>
    rcases ih with rp | pr
    · by_cases back : Sub p r
      · have eq : r = p := funext fun x => propext ⟨rp x, back x⟩
        subst r
        exact Or.inr (fun _ h => h)
      exact Or.inl (regular r hr rp back)
    exact Or.inr fun x hx => extendsSet x (pr x hx)
  | @union C _ ih =>
    by_cases h : ∀ r, C r → Sub r p
    · left
      rintro x ⟨r, hr, hx⟩
      exact h r hr x hx
    right
    intro x hx
    apply Classical.byContradiction
    intro no
    exact h (fun r hr => (ih r hr).resolve_right (fun pr => no ⟨r, hr, pr x hx⟩))

theorem regular_stage (extendsSet : ∀ {r}, Sub r (next r)) {p : A → Prop} (hp : Steps next p) : Regular next p := by
  classical
  induction hp with
  | @step r _ ih =>
    intro q hq _ no
    have qr := (gap extendsSet ih hq).resolve_right no
    by_cases back : Sub r q
    · have eq : q = r := funext fun x => propext ⟨qr x, back x⟩
      subst q
      exact fun _ h => h
    exact fun x hx => extendsSet x (ih q hq qr back x hx)
  | @union C _ ih =>
    intro q hq _ no
    obtain ⟨r, hr, rq⟩ : ∃ r, C r ∧ ¬ Sub r q := by
      apply Classical.byContradiction
      intro bad
      apply no
      rintro x ⟨r, hr, hx⟩
      exact Classical.byContradiction fun e => bad ⟨r, hr, fun rq => e (rq x hx)⟩
    have qr := (gap extendsSet (ih r hr) hq).resolve_right (fun h => rq fun x hx => h x (extendsSet x hx))
    exact fun x hx => ⟨r, hr, ih r hr q hq qr rq x hx⟩

theorem comparable_steps (extendsSet : ∀ {r}, Sub r (next r))
    {p q : A → Prop} (hp : Steps next p) (hq : Steps next q) : Sub p q ∨ Sub q p :=
  (gap extendsSet (regular_stage extendsSet hq) hp).imp_right
    fun h x hx => h x (extendsSet x hx)

abbrev Stage (p : A → Prop) : Prop := Steps add p

theorem every (x : A) : join Stage x := by
  classical
  apply Classical.byContradiction
  intro no
  have g : Stage (join (Stage (A := A))) := .union fun _ h => h
  have e : ∃ y : A, ¬ join Stage y := ⟨x, no⟩
  apply Classical.choose_spec e
  refine ⟨_, Steps.step g, Or.inr ?_⟩
  simp [e]

def earlier (x y : A) : Prop := ∀ p, Stage p → p y → p x

theorem comparable (x y : A) : earlier x y ∨ earlier y x := by
  classical
  by_cases h : earlier x y
  · exact Or.inl h
  right
  intro q hq hx
  apply Classical.byContradiction
  intro no
  apply h
  intro p hp hy
  exact ((gap grow (regular_stage grow hp) hq).resolve_right
    (fun e => no (e y (grow y hy)))) x hx

theorem separated {x y : A} (xy : earlier x y) (yx : earlier y x) : x = y := by
  classical
  apply Classical.byContradiction
  intro ne
  have never : ∀ p, Stage p → ¬ p x := by
    intro p hp
    induction hp with
    | @step p hp ih =>
      intro hx
      have hy := yx _ (.step hp) hx
      have ny : ¬ p y := fun e => ih (xy p hp e)
      have e : ∃ z, ¬ p z := ⟨x, ih⟩
      simp [add, ih, ny, e] at hx hy
      exact ne (hx.trans hy.symm)
    | @union C _ ih =>
      rintro ⟨p, hp, hx⟩
      exact ih p hp hx
  obtain ⟨p, hp, hx⟩ := every x
  exact never p hp hx

def ballot (A : Type u) (t : Bool) : Ranking A t where
  ge := earlier
  refl _ _ _ h := h
  trans := fun h k p hp hz => h p hp (k p hp hz)
  total := comparable
  antisymm := fun _ {_ _} h k => separated h k

end Construction

/-- The domain and codomain independently allow or disallow ties.
    If the electorate is empty, Pareto is already inconsistent. -/
theorem arrow (three : Three A) (finite : FiniteVoters I)
    (pareto : Pareto F) (iia : IIA F) : ∃ i, Dictator F i := by
  let r := Construction.ballot A t
  obtain ⟨b, _, _, _⟩ := (show Three A from three)
  obtain ⟨i, pivot⟩ := pivotal_exists three finite pareto iia r b
  exact ⟨i, pivotal_dictator three finite pareto iia r pivot⟩

/-! ## Uniqueness, exactness and the strict-order theorem -/

theorem unique_dictator (three : Three A) {i j : I}
    (di : Dictator F i) (dj : Dictator F j) : i = j := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨a, b, _, hab, _⟩ := three
  let P : Profile I A t := fun k => place (Construction.ballot A t) a (k = i)
  exact asymm (di a b P (place_high rfl b (Ne.symm hab)))
    (dj b a P (place_low (Ne.symm ne) b (Ne.symm hab)))

theorem unique_arrow (three : Three A) (finite : FiniteVoters I)
    (pareto : Pareto F) (iia : IIA F) :
    ∃ i, Dictator F i ∧ ∀ j, Dictator F j → j = i := by
  obtain ⟨i, di⟩ := arrow three finite pareto iia
  exact ⟨i, di, fun _ dj => unique_dictator three dj di⟩

theorem impossible (three : Three A) (finite : FiniteVoters I)
    (pareto : Pareto F) (iia : IIA F) (no_dictator : ∀ i, ¬ Dictator F i) : False := by
  obtain ⟨i, d⟩ := arrow three finite pareto iia
  exact no_dictator i d

theorem exact_of_strict_agreement {i : I}
    (same : ∀ P x y, (F P).over x y ↔ (P i).over x y) : Exact F i := by
  intro P x y
  exact (weak_iff_not_over _ _ _).trans
    ((not_congr (same P y x)).trans (weak_iff_not_over _ _ _).symm)

theorem exact_of_strict_ballots {G : Rule I A false s} {i : I}
    (di : Dictator G i) : Exact G i := by
  apply exact_of_strict_agreement
  intro P x y
  refine ⟨fun soc yx => ?_, di x y P⟩
  have alt : (P i).over y x :=
    fun xy => different soc ((P i).antisymm rfl xy yx)
  exact asymm soc (di y x P alt)

theorem ranking_ext {r q : Ranking A t} (h : ∀ x y, r.ge x y ↔ q.ge x y) : r = q := by
  have eg : r.ge = q.ge := funext fun x => funext fun y => propext (h x y)
  cases r
  cases q
  congr

/-- The same unrestricted strict-order conclusion as AFP Arrow_Order.Reconstruction.
    This Lean derivation uses the first proof's pivot, not pairwise neutrality. -/
theorem arrow_order {G : Rule I A false false} (three : Three A) (finite : FiniteVoters I)
    (pareto : Pareto G) (iia : IIA G) : ∃ i, ∀ P, G P = P i := by
  obtain ⟨i, di⟩ := arrow three finite pareto iia
  exact ⟨i, fun P => ranking_ext (exact_of_strict_ballots di P)⟩

/-- On strict individual rankings, directed and full-comparison IIA agree. -/
theorem strict_iia {G : Rule I A false s} (iia : IIA G) : DirectedIIA G := by
  intro P Q x y h
  apply iia
  intro i
  refine ⟨h i, ?_⟩
  have rev : ∀ r : Ranking A false, r.over y x ↔ (x ≠ y ∧ ¬ r.over x y) := by
    intro r
    constructor
    · exact fun e => ⟨Ne.symm (different e), asymm e⟩
    rintro ⟨ne, hn⟩ xy
    exact ne (r.antisymm rfl xy ((weak_iff_not_over _ _ _).mpr hn))
  rw [rev, rev, h i]

/-- Directed IIA has an extra consequence when ballots can tie. Keep all
    strict x-over-y supporters fixed and let the dictator now prefer y. -/
theorem directed_exact (d : DirectedIIA F) {i : I} (di : Dictator F i) : Exact F i := by
  classical
  apply exact_of_strict_agreement
  intro P x y
  refine ⟨fun h => ?_, di x y P⟩
  apply Classical.byContradiction
  intro no
  let Q : Profile I A t := fun j => if j = i then place (P i) y True else P j
  have oppose : (Q i).over y x := by
    simp only [Q, ite_true]
    exact place_high True.intro x (different h)
  have same : ∀ j, (P j).over x y ↔ (Q j).over x y := by
    intro j
    by_cases eq : j = i
    · subst j
      exact iff_of_false no (asymm oppose)
    simp [Q, eq]
  exact asymm ((d P Q x y same).mp h) (di y x Q oppose)

theorem arrow_directed (three : Three A) (finite : FiniteVoters I)
    (pareto : Pareto F) (d : DirectedIIA F) : ∃ i, Exact F i := by
  obtain ⟨i, di⟩ := arrow three finite pareto d.ordinary
  exact ⟨i, directed_exact d di⟩

/-- Projection is an actual admissible rule in either common tie convention. -/
theorem projection (i : I) :
    ∃ G : Rule I A t t, Pareto G ∧ DirectedIIA G ∧ Exact G i :=
  ⟨fun P => P i, (fun _ _ _ all => all i), (fun _ _ _ _ h => h i), fun _ _ _ => Iff.rfl⟩

/-! ## Utility representation (Nipkow, §4.1)

A score counts weakly lower candidates in a list covering the agenda.
Repeated list entries do not affect the represented preorder. -/
namespace Utility

/-- The count is also used for the Borda sensitivity test below. -/
noncomputable def count (r : Ranking A t) (x : A) : List A → Nat := by
  classical
  exact List.foldr (fun y n => if r.ge x y then n + 1 else n) 0

theorem count_mono {r : Ranking A t} {x y : A} (xy : r.ge x y) (L : List A) :
    count r y L ≤ count r x L := by
  classical
  induction L with
  | nil => exact Nat.le_refl 0
  | cons z rest ih =>
    unfold count at *
    simp only [List.foldr_cons]
    by_cases yz : r.ge y z
    · simp only [yz, r.trans xy yz, ite_true]
      omega
    simp only [ite_eq_right yz]
    split <;> omega

theorem count_strict {r : Ranking A t} {x y : A} (xy : r.over x y)
    (L : List A) (h : x ∈ L) : count r y L < count r x L := by
  classical
  induction L with
  | nil => contradiction
  | cons z rest ih =>
    have mono := count_mono (weak xy) rest
    unfold count at *
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with eq | tail
    · subst z
      simp only [r.refl x, ite_true, ite_eq_right (show ¬r.ge y x from xy)]
      omega
    specialize ih tail
    by_cases yz : r.ge y z
    · simp only [yz, r.trans (weak xy) yz, ite_true]
      omega
    simp only [ite_eq_right yz]
    split <;> omega

theorem count_represents (r : Ranking A t) (L : List A) (cover : ∀ x, x ∈ L)
    (x y : A) : count r y L ≤ count r x L ↔ r.ge x y := by
  constructor
  · intro le
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_lt (count_strict (x := y) (y := x) (r := r) no L (cover y)) le
  exact fun h => count_mono h L

/-- A totally ordered score scale, with increasing labels for finite levels.
    Neither addition nor continuity is required. -/
structure Scale (U : Type w) where
  order : Ranking U false
  label : Nat → U
  faithful : ∀ n m, order.ge (label n) (label m) ↔ m ≤ n

def naturals : Scale Nat where
  order := {
    ge := fun n m => m ≤ n
    refl := Nat.le_refl
    trans := fun a b => Nat.le_trans b a
    total := fun n m => Nat.le_total m n
    antisymm := fun _ {_ _} a b => Nat.le_antisymm b a }
  label := id
  faithful := fun _ _ => Iff.rfl

def induced (scale : Scale U) (f : A → U) : Ranking A true where
  ge x y := scale.order.ge (f x) (f y)
  refl x := scale.order.refl (f x)
  trans := fun h k => scale.order.trans h k
  total x y := scale.order.total (f x) (f y)
  antisymm := by simp

noncomputable def encode (scale : Scale U) (L : List A) (r : Ranking A true) : A → U :=
  fun x => scale.label (count r x L)

theorem decode (scale : Scale U) (L : List A) (cover : ∀ x, x ∈ L)
    (r : Ranking A true) : induced scale (encode scale L r) = r :=
  ranking_ext fun x y =>
    (scale.faithful (count r x L) (count r y L)).trans (count_represents r L cover x y)

abbrev Scores (I : Type v) (A : Type u) (U : Type w) := I → A → U
abbrev Method (I : Type v) (A : Type u) (U : Type w) := Scores I A U → A → U

def Unanimity (scale : Scale U) (G : Method I A U) : Prop :=
  ∀ (P : Scores I A U) x y,
    (∀ i, scale.order.over (P i x) (P i y)) → scale.order.over (G P x) (G P y)

def Independence (scale : Scale U) (G : Method I A U) : Prop :=
  ∀ (P Q : Scores I A U) x y,
    (∀ i, Agree (induced scale (P i)) (induced scale (Q i)) x y) →
    (scale.order.over (G P x) (G P y) ↔ scale.order.over (G Q x) (G Q y))

def Directed (scale : Scale U) (G : Method I A U) : Prop :=
  ∀ (P Q : Scores I A U) x y,
    (∀ i, scale.order.over (P i x) (P i y) ↔ scale.order.over (Q i x) (Q i y)) →
    (scale.order.over (G P x) (G P y) ↔ scale.order.over (G Q x) (G Q y))

def Decides (scale : Scale U) (G : Method I A U) (i : I) : Prop :=
  ∀ (P : Scores I A U) x y, scale.order.over (P i x) (P i y) →
    scale.order.over (G P x) (G P y)

noncomputable def ordinal (scale : Scale U) (L : List A) (G : Method I A U) :
    Rule I A true true := fun P => induced scale (G (fun j => encode scale L (P j)))

theorem ordinal_pareto {scale : Scale U} {G : Method I A U}
    (L : List A) (cover : ∀ x, x ∈ L) (u : Unanimity scale G) :
    Pareto (ordinal scale L G) := by
  intro P x y h
  apply u
  intro i
  change (induced scale (encode scale L (P i))).over x y
  exact (decode scale L cover (P i)).symm ▸ h i

theorem ordinal_iia {scale : Scale U} {G : Method I A U}
    (L : List A) (cover : ∀ x, x ∈ L) (d : Independence scale G) :
    IIA (ordinal scale L G) := by
  intro P Q x y h
  apply d
  intro i
  simp only [decode scale L cover]
  exact h i

/-- Numerical version using ordinary IIA, allowing indifference throughout. -/
theorem utility_arrow {scale : Scale U} {G : Method I A U}
    (three : Three A) (finite : FiniteVoters I)
    (agenda : ∃ L : List A, ∀ x, x ∈ L) (u : Unanimity scale G) (d : Independence scale G) :
    ∃ i, Decides scale G i := by
  obtain ⟨L, cover⟩ := agenda
  obtain ⟨i, di⟩ := arrow three finite (ordinal_pareto L cover u) (ordinal_iia L cover d)
  refine ⟨i, ?_⟩
  intro P x y h
  let R : Profile I A true := fun j => induced scale (P j)
  let Q : Scores I A U := fun j => encode scale L (R j)
  have keep : ∀ j, Agree (induced scale (Q j)) (induced scale (P j)) x y := by
    intro j
    unfold Q
    rw [decode scale L cover]
    exact ⟨Iff.rfl, Iff.rfl⟩
  exact (d Q P x y keep).mp (di x y R h)

/-- The one-direction predicate used in AFP Arrow_Utility suffices. -/
theorem arrow_utility {scale : Scale U} {G : Method I A U}
    (three : Three A) (finite : FiniteVoters I)
    (agenda : ∃ L : List A, ∀ x, x ∈ L) (u : Unanimity scale G) (d : Directed scale G) :
    ∃ i, Decides scale G i :=
  utility_arrow three finite agenda u fun P Q x y h => d P Q x y fun j => (h j).1

end Utility

/-! ## Independent strict-order derivation (Nipkow, §5)

The neutral-pair proof does not invoke the extremal lemma, the first
dictatorship theorem, or finiteness of the alternative type. -/
namespace Neutral

variable {G : Rule I A false false}

theorem opposite (r : Ranking A false) {x y : A} (ne : x ≠ y) :
    r.over y x ↔ ¬ r.over x y := by
  refine ⟨fun h => asymm h, fun h xy => ?_⟩
  exact ne (r.antisymm rfl xy ((weak_iff_not_over _ _ _).mpr h))

theorem on_top {x y : A} (xy : x ≠ y) (r : Ranking A false) (p : Prop) :
    (place r x p).over x y ↔ p :=
  ⟨fun top => Classical.byContradiction
    fun no => asymm top (place_low no y (Ne.symm xy)), fun h => place_high h y (Ne.symm xy)⟩

theorem on_bottom {x y : A} (xy : x ≠ y) (r : Ranking A false) (p : Prop) :
    (place r y (¬ p)).over x y ↔ p := by
  classical
  rw [opposite _ (Ne.symm xy), on_top (Ne.symm xy)]
  exact Classical.not_not

noncomputable def canonical (S : I → Prop) (x : A) : Profile I A false :=
  fun i => place (Construction.ballot A false) x (S i)

def Wins (G : Rule I A false false) (S : I → Prop) (x y : A) : Prop :=
  (G (canonical S x)).over x y

theorem support (iia : DirectedIIA G) {S : I → Prop} {x y : A} (xy : x ≠ y)
    (P : Profile I A false) (v : ∀ i, (P i).over x y ↔ S i) :
    (G P).over x y ↔ Wins G S x y :=
  iia P _ x y fun i => (v i).trans (on_top xy _ _).symm

theorem dual (iia : DirectedIIA G) (S : I → Prop) {x y : A} (xy : x ≠ y) :
    Wins G (fun i => ¬ S i) y x ↔ ¬ Wins G S x y := by
  have h : ∀ i, (canonical S x i).over y x ↔ ¬ S i :=
    fun i => (opposite _ xy).trans (not_congr (on_top xy _ _))
  exact (support iia (Ne.symm xy) (canonical S x) h).symm.trans (opposite _ xy)

/-- Keep x fixed. Unanimously insert y above z without changing either
    support set x over y or x over z. -/
theorem move_second (pareto : Pareto G) (iia : DirectedIIA G) {S : I → Prop}
    {x y z : A} (xy : x ≠ y) (xz : x ≠ z) (win : Wins G S x y) : Wins G S x z := by
  by_cases same : y = z
  · subst z
    exact win
  let r := place (Construction.ballot A false) y True
  let P : Profile I A false := fun i => place r x (S i)
  have x_y := (support iia xy P fun i => on_top xy r (S i)).mpr win
  have y_z := pareto P y z fun i =>
    (place_rest (r := r) (up := S i) (Ne.symm xy) (Ne.symm xz)).1.mpr
      (place_high True.intro z (Ne.symm same))
  exact (support iia xz P fun i => on_top xz r (S i)).mp (chain x_y y_z)

theorem move_first (pareto : Pareto G) (iia : DirectedIIA G) {S : I → Prop}
    {x y z : A} (xy : x ≠ y) (zy : z ≠ y) (win : Wins G S x y) : Wins G S z y := by
  apply Classical.byContradiction
  intro no
  exact (dual iia S xy).mp
    (move_second pareto iia (Ne.symm zy) (Ne.symm xy) ((dual iia S zy).mpr no)) win

/-- Choose a single z distinct from the two first coordinates.
    (x,y) → (x,z) → (u,z) → (u,v) covers overlapping and reversed pairs. -/
theorem transport (three : Three A) (pareto : Pareto G) (iia : DirectedIIA G)
    {S : I → Prop} {x y u v : A} (xy : x ≠ y) (uv : u ≠ v) (win : Wins G S x y) :
    Wins G S u v := by
  obtain ⟨z, zx, zu⟩ := three.third x u
  exact move_second pareto iia (Ne.symm zu) uv
    (move_first pareto iia (Ne.symm zx) (Ne.symm zu)
      (move_second pareto iia xy (Ne.symm zx) win))

/-- The two-profile, two-pair statement of Nipkow's Lemma 3. -/
theorem pairwise_neutrality (three : Three A) (pareto : Pareto G) (iia : DirectedIIA G)
    {x y u v : A} (xy : x ≠ y) (uv : u ≠ v) (P Q : Profile I A false)
    (h : ∀ i, (P i).over x y ↔ (Q i).over u v) : (G P).over x y ↔ (G Q).over u v := by
  let S := fun i => (Q i).over u v
  exact (support iia xy P h).trans
    ((show Wins G S x y ↔ Wins G S u v from
      ⟨transport three pareto iia xy uv, transport three pareto iia uv xy⟩).trans
      (support iia uv Q (fun _ => Iff.rfl)).symm)

/-- Membership rather than a numerical voter index describes the sweep.
    Repeating an index cannot create a swing. -/
theorem swing_on_list (pareto : Pareto G) {a b : A} (ab : a ≠ b)
    (voters : List I) (win : Wins G (fun j => j ∈ voters) a b) :
    ∃ i, ∃ S : I → Prop, ¬ S i ∧ ¬ Wins G S a b ∧ Wins G (fun j => j = i ∨ S j) a b := by
  classical
  induction voters with
  | nil =>
    exact False.elim (asymm win (pareto _ b a fun j => place_low (by simp) b (Ne.symm ab)))
  | cons i rest ih =>
    by_cases earlier : Wins G (fun j => j ∈ rest) a b
    · exact ih earlier
    have fresh : i ∉ rest := by
      intro mem
      have eq : (fun j => j ∈ i :: rest) = (fun j => j ∈ rest) := by
        funext j
        apply propext
        rw [List.mem_cons]
        exact ⟨fun e => e.elim (fun h => h.symm ▸ mem) id, Or.inr⟩
      exact earlier (eq ▸ win)
    refine ⟨i, fun j => j ∈ rest, fresh, earlier, ?_⟩
    simpa only [List.mem_cons] using win

theorem swing (finite : FiniteVoters I) (pareto : Pareto G) (iia : DirectedIIA G)
    {a b : A} (ab : a ≠ b) :
    ∃ i, ∃ S : I → Prop, ¬ S i ∧ Wins G (fun j => ¬S j) b a ∧
      Wins G (fun j => j = i ∨ S j) a b := by
  obtain ⟨L, cover⟩ := finite
  have full : Wins G (fun j => j ∈ L) a b :=
    pareto _ a b fun j => place_high (cover j) b (Ne.symm ab)
  obtain ⟨i, S, hi, no, yes⟩ := swing_on_list pareto ab L full
  exact ⟨i, S, hi, (dual iia S ab).mpr no, yes⟩

theorem swing_dictator (three : Three A) (pareto : Pareto G) (iia : DirectedIIA G)
    {a b : A} (ab : a ≠ b) {i : I} {S : I → Prop} (hi : ¬ S i)
    (before : Wins G (fun j => ¬ S j) b a)
    (after : Wins G (fun j => j = i ∨ S j) a b) : Dictator G i := by
  classical
  intro x y P h
  obtain ⟨z, zx, zy⟩ := three.third x y
  have xz := Ne.symm zx
  have yz := Ne.symm zy
  have xy := different h
  let Q : Profile I A false := fun j =>
    if j = i then between (P j) x z else place (P j) z (¬ S j)
  have x_z : (G Q).over x z := by
    apply (support iia xz Q (S := fun j => j = i ∨ S j) ?_).mpr
      (transport three pareto iia ab xz after)
    intro j
    by_cases eq : j = i
    · subst j
      simp only [Q, ite_true]
      exact iff_of_true (between_left _ xz) (Or.inl True.intro)
    simp only [Q, ite_eq_right eq, eq, false_or]
    exact on_bottom xz _ _
  have z_y : (G Q).over z y := by
    apply (support iia zy Q (S := fun j => ¬ S j) ?_).mpr
      (transport three pareto iia (Ne.symm ab) zy before)
    intro j
    by_cases eq : j = i
    · subst j
      simp only [Q, ite_true]
      exact iff_of_true (between_right _ xz yz xy) hi
    simp only [Q, ite_eq_right eq]
    exact on_top zy _ _
  apply (iia Q P x y ?_).mp (chain x_z z_y)
  intro j
  by_cases eq : j = i
  · subst j
    simp only [Q, ite_true]
    exact iff_of_true (chain (between_left _ xz) (between_right _ xz yz xy)) h
  simp only [Q, ite_eq_right eq]
  exact (place_rest xz yz).1

/-- Geanakoplos's third proof adapted from Nipkow, §5.2. -/
theorem arrow_order (three : Three A) (finite : FiniteVoters I)
    (pareto : Pareto G) (iia : DirectedIIA G) : ∃ i, ∀ P, G P = P i := by
  obtain ⟨a, b, _, ab, _⟩ := (show Three A from three)
  obtain ⟨i, _, hi, before, after⟩ := swing finite pareto iia ab
  have di := swing_dictator three pareto iia ab hi before after
  exact ⟨i, fun P => ranking_ext (exact_of_strict_ballots di P)⟩

end Neutral

/-! ## Application of the second proof (Nipkow, §6)

A social choice function returns a winner. Strategy-proofness and
surjectivity suffice to derive a strict social welfare function for Reconstruction.
-/
namespace Choice
abbrev Election (I : Type v) (A : Type u) := Profile I A false → A

variable {f : Election I A}

def Onto (f : Election I A) : Prop := ∀ a, ∃ P, f P = a

noncomputable def report (P : Profile I A false) (i : I) (r : Ranking A false) :
    Profile I A false := by
  classical
  exact fun j => if j = i then r else P j

def Manipulable (f : Election I A) : Prop :=
  ∃ (P : Profile I A false) (i : I) (r : Ranking A false), (P i).over (f (report P i r)) (f P)

def Dictatorial (f : Election I A) (i : I) : Prop := ∀ P : Profile I A false, (P i).high (f P)

/-- If the winner changes, each reported ranking prefers its own winner. -/
theorem one_change (safe : ¬ Manipulable f) (P Q : Profile I A false) (i : I)
    (same : ∀ j, j ≠ i → P j = Q j) (changed : f P ≠ f Q) : (P i).over (f P) (f Q) := by
  have eq : report P i (Q i) = Q := by
    funext j
    by_cases e : j = i
    · subst j
      simp [report]
    simp [report, e, same j e]
  apply (Neutral.opposite _ (Ne.symm changed)).mpr
  intro h
  exact safe ⟨P, i, Q i, by rw [eq]; exact h⟩

theorem strategy_proof :
    ¬ Manipulable f ↔ ∀ (P Q : Profile I A false) i, (∀ j, j ≠ i → P j = Q j) → f P ≠ f Q →
      (P i).over (f P) (f Q) ∧ (Q i).over (f Q) (f P) := by
  constructor
  · intro safe P Q i same change
    exact ⟨one_change safe P Q i same change,
      one_change safe Q P i (fun j ne => (same j ne).symm) (Ne.symm change)⟩
  rintro h ⟨P, i, r, better⟩
  have same : ∀ j, j ≠ i → P j = report P i r j := by
    intro j ne
    simp [report, ne]
  exact asymm better (h P _ i same (Ne.symm (different better))).1

noncomputable def hybrid (P Q : Profile I A false) (L : List I) : Profile I A false := by
  classical
  exact fun j => if j ∈ L then Q j else P j

/-- A finite change of profile decomposes into unilateral changes.
    In each nontrivial step the changed ballot goes from P i to Q i. -/
theorem sweep (finite : FiniteVoters I) (P Q : Profile I A false)
    (invariant : Profile I A false → Prop) (start : invariant P)
    (step : ∀ (R T : Profile I A false) i, R i = P i → T i = Q i →
      (∀ j, j ≠ i → R j = T j) → invariant R → invariant T) : invariant Q := by
  classical
  obtain ⟨L, cover⟩ := finite
  have done : hybrid P Q L = Q := funext fun j => by simp [hybrid, cover j]
  rw [← done]
  clear done cover
  induction L with
  | nil =>
    have eq : hybrid P Q [] = P := funext fun j => by simp [hybrid]
    exact eq.symm ▸ start
  | cons i rest ih =>
    by_cases old : i ∈ rest
    · have eq : hybrid P Q (i :: rest) = hybrid P Q rest := by
        funext j
        by_cases eq : j = i
        · subst j
          simp [hybrid, old]
        simp [hybrid, eq]
      exact eq.symm ▸ ih
    apply step (hybrid P Q rest) (hybrid P Q (i :: rest)) i _ _ _ ih
    · simp [hybrid, old]
    · simp [hybrid]
    intro j hj
    simp [hybrid, hj]

theorem monotonicity (finite : FiniteVoters I) (safe : ¬ Manipulable f)
    (P Q : Profile I A false) (raise : ∀ i y, (P i).over (f P) y → (Q i).over (f P) y) :
    f Q = f P := by
  apply sweep finite P Q (fun R => f R = f P) rfl
  intro R T i fromP toQ same winner
  by_cases change : f R = f T
  · exact change.symm.trans winner
  obtain ⟨old, new⟩ := strategy_proof.mp safe R T i same change
  rw [fromP, winner] at old
  rw [toQ, winner] at new
  exact False.elim (asymm new (raise i _ old))

theorem top_unanimity (finite : FiniteVoters I) (safe : ¬ Manipulable f)
    (onto : Onto f) (P : Profile I A false) (S : A → Prop) (some : ∃ x, S x)
    (above : ∀ i x y, S x → ¬ S y → (P i).over x y) : S (f P) := by
  obtain ⟨a, sa⟩ := some
  obtain ⟨R, win⟩ := onto a
  apply sweep finite R P (fun Q => S (f Q)) (by rw [win]; exact sa)
  intro Q T i _ toP same h
  by_cases change : f Q = f T
  · exact change ▸ h
  have better := (strategy_proof.mp safe Q T i same change).2
  rw [toP] at better
  exact Classical.byContradiction fun no => asymm better (above i _ _ h no)

noncomputable def promote (P : Profile I A false) (S : A → Prop) : Profile I A false := by
  classical
  exact fun i => (P i).tiers (fun x => if S x then 1 else 0)

theorem promoted_above {P : Profile I A false} {S : A → Prop}
    {i : I} {x y : A} (hx : S x) (hy : ¬ S y) : (promote P S i).over x y := by
  unfold promote
  apply higher
  simp [hx, hy]

theorem promoted_inside {P : Profile I A false} {S : A → Prop}
    {i : I} {x y : A} (hx : S x) (hy : S y) :
    (promote P S i).over x y ↔ (P i).over x y := by
  unfold promote
  apply same_tier
  simp [hx, hy]

theorem promote_wins (finite : FiniteVoters I) (safe : ¬ Manipulable f) (onto : Onto f)
    (P : Profile I A false) (S : A → Prop) (some : ∃ x, S x) : S (f (promote P S)) :=
  top_unanimity finite safe onto _ S some fun _ _ _ hx hy => promoted_above hx hy

theorem contract (finite : FiniteVoters I) (safe : ¬ Manipulable f)
    {P : Profile I A false} {S T : A → Prop} (subset : ∀ x, T x → S x)
    {x : A} (win : f (promote P S) = x) (keep : T x) : f (promote P T) = x := by
  apply Eq.trans _ win
  apply monotonicity finite safe
  intro i y h
  rw [win] at h ⊢
  by_cases ty : T y
  · exact (promoted_inside keep ty).mpr
      ((promoted_inside (subset x keep) (subset y ty)).mp h)
  exact promoted_above keep ty

def pair (x y : A) : A → Prop := fun z => z = x ∨ z = y

theorem pair_swap (x y : A) : pair x y = pair y x :=
  funext fun _ => propext or_comm

def prefer (f : Election I A) (P : Profile I A false) (x y : A) : Prop :=
  f (promote P (pair x y)) = x

theorem pair_total (finite : FiniteVoters I) (safe : ¬ Manipulable f) (onto : Onto f)
    (P : Profile I A false) (x y : A) : prefer f P x y ∨ prefer f P y x := by
  unfold prefer
  rw [pair_swap y x]
  exact promote_wins finite safe onto P (pair x y) ⟨x, Or.inl rfl⟩

theorem pair_antisymm {P : Profile I A false} {x y : A}
    (h : prefer f P x y) (k : prefer f P y x) : x = y := by
  unfold prefer at *
  rw [pair_swap y x] at k
  exact h.symm.trans k

theorem pair_trans (finite : FiniteVoters I) (safe : ¬ Manipulable f) (onto : Onto f)
    {P : Profile I A false} {x y z : A} (xy : prefer f P x y) (yz : prefer f P y z) :
    prefer f P x z := by
  by_cases e : x = y
  · subst y
    exact yz
  by_cases e' : y = z
  · subst z
    exact xy
  let T := fun a => a = x ∨ a = y ∨ a = z
  have select := promote_wins finite safe onto P T ⟨x, Or.inl rfl⟩
  rcases select with wx | wy | wz
  · exact contract finite safe (T := pair x z)
      (fun _ h => h.imp_right (fun az => Or.inr az)) wx (Or.inl rfl)
  · have other := contract finite safe (T := pair x y)
      (fun _ h => h.imp_right (fun ay => Or.inl ay)) wy (Or.inr rfl)
    exact False.elim (e (Eq.trans (Eq.symm xy) other))
  have other := contract finite safe (T := pair y z)
    (fun _ h => Or.inr h) wz (Or.inr rfl)
  exact False.elim (e' (Eq.trans (Eq.symm yz) other))

noncomputable def welfare (finite : FiniteVoters I) (safe : ¬ Manipulable f) (onto : Onto f) :
    Rule I A false false := fun P => {
  ge := prefer f P
  refl := fun x => (pair_total finite safe onto P x x).elim id id
  trans := pair_trans finite safe onto
  total := pair_total finite safe onto P
  antisymm := fun _ => pair_antisymm }

theorem welfare_over (finite : FiniteVoters I) (safe : ¬ Manipulable f) (onto : Onto f)
    {P : Profile I A false} {x y : A} :
    (welfare finite safe onto P).over x y ↔ x ≠ y ∧ prefer f P x y :=
  ⟨fun h => ⟨different h, weak h⟩, fun ⟨ne, h⟩ k => ne (pair_antisymm h k)⟩

theorem welfare_pareto (finite : FiniteVoters I) (nonempty : Nonempty I)
    (safe : ¬ Manipulable f) (onto : Onto f) : Pareto (welfare finite safe onto) := by
  intro P x y h
  obtain ⟨i⟩ := nonempty
  apply (welfare_over finite safe onto).mpr
  refine ⟨different (h i), ?_⟩
  apply top_unanimity finite safe onto (promote P (pair x y)) (fun a => a = x) ⟨x, rfl⟩
  intro j a b eq ne
  subst a
  by_cases inside : pair x y b
  · have by' : b = y := inside.resolve_left ne
    subst b
    exact (promoted_inside (S := pair x y) (Or.inl rfl) (Or.inr rfl)).mpr (h j)
  exact promoted_above (Or.inl rfl) inside

theorem preserve_pair (finite : FiniteVoters I) (safe : ¬ Manipulable f)
    {P Q : Profile I A false} {x y : A} (h : ∀ i, (P i).over x y ↔ (Q i).over x y)
    (win : prefer f P x y) : prefer f Q x y := by
  unfold prefer at *
  apply Eq.trans _ win
  apply monotonicity finite safe
  intro i z hz
  rw [win] at hz ⊢
  by_cases inside : pair x y z
  · have zy : z = y := inside.resolve_left (Ne.symm (different hz))
    subst z
    exact (promoted_inside (S := pair x y) (Or.inl rfl) (Or.inr rfl)).mpr
      ((h i).mp ((promoted_inside (S := pair x y) (Or.inl rfl) (Or.inr rfl)).mp hz))
  exact promoted_above (Or.inl rfl) inside

theorem welfare_iia (finite : FiniteVoters I) (safe : ¬ Manipulable f) (onto : Onto f) :
    DirectedIIA (welfare finite safe onto) := by
  intro P Q x y same
  rw [welfare_over, welfare_over]
  exact and_congr_right fun _ =>
    ⟨preserve_pair finite safe same, preserve_pair finite safe (fun i => (same i).symm)⟩

theorem gibbard_satterthwaite (three : Three A) (finite : FiniteVoters I)
    (nonempty : Nonempty I) (safe : ¬ Manipulable f) (onto : Onto f) :
    ∃ i, Dictatorial f i := by
  obtain ⟨i, eq⟩ := Neutral.arrow_order three finite (welfare_pareto finite nonempty safe onto)
    (welfare_iia finite safe onto)
  refine ⟨i, ?_⟩
  intro P x ne
  rw [← eq P]
  apply (welfare_over finite safe onto).mpr
  refine ⟨Ne.symm ne, ?_⟩
  unfold prefer
  apply monotonicity finite safe
  intro j y hy
  by_cases inside : pair (f P) x y
  · exact (promoted_inside (S := pair (f P) x) (Or.inl rfl) inside).mpr hy
  exact promoted_above (Or.inl rfl) inside

end Choice

/-! ## Sensitivity and non-vacuity tests -/
namespace Examples

def tied (A : Type u) : Ranking A true where
  ge _ _ := True
  refl _ := True.intro
  trans := fun _ _ => True.intro
  total _ _ := Or.inl True.intro
  antisymm := by simp

/-- A lexicographic refinement consults q only on ties in r. -/
def refineBy (r : Ranking A true) (q : Ranking A t) : Ranking A t where
  ge x y := r.ge x y ∧ (r.ge y x → q.ge x y)
  refl x := ⟨r.refl x, fun _ => q.refl x⟩
  trans := by
    intro x y z h k
    exact ⟨r.trans h.1 k.1,
      fun zx => q.trans (h.2 (r.trans k.1 zx)) (k.2 (r.trans zx h.1))⟩
  total := by
    intro x y
    by_cases xy : r.ge x y
    · by_cases yx : r.ge y x
      · exact (q.total x y).imp (fun e => ⟨xy, fun _ => e⟩) (fun e => ⟨yx, fun _ => e⟩)
      exact Or.inl ⟨xy, fun h => False.elim (yx h)⟩
    exact Or.inr ⟨(r.total y x).resolve_right xy, fun h => False.elim (xy h)⟩
  antisymm := by
    intro noTies x y h k
    exact q.antisymm noTies (h.2 k.1) (k.2 h.1)

theorem refine_over {p r : Ranking A true} {q v' : Ranking A t} {x y : A}
    (a : Agree p r x y) (b : Agree q v' x y) :
    (refineBy p q).over x y ↔ (refineBy r v').over x y := by
  have ge {t₁ t₂ : Bool} {u : Ranking A t₁} {v : Ranking A t₂} {c d : A}
      (h : u.over c d ↔ v.over c d) : u.ge d c ↔ v.ge d c :=
    (weak_iff_not_over _ _ _).trans ((not_congr h).trans (weak_iff_not_over _ _ _).symm)
  exact not_congr (and_congr (ge a.1) (imp_congr (ge a.2) (ge b.1)))

theorem strict_output_possible (i : I) :
    ∃ G : Rule I A true false, Pareto G ∧ IIA G ∧ Dictator G i := by
  let r := Construction.ballot A false
  let G : Rule I A true false := fun P => refineBy (P i) r
  have first : Dictator G i := fun _ _ _ h e => h e.1
  exact ⟨G, fun P x y h => first x y P (h i),
    fun _ _ _ _ h => refine_over (h i) ⟨Iff.rfl, Iff.rfl⟩, first⟩

theorem strict_output_impossible {G : Rule I A true false}
    (three : Three A) (finite : FiniteVoters I) (u : Pareto G) (d : DirectedIIA G) : False := by
  obtain ⟨_, exactBallot⟩ := arrow_directed three finite u d
  obtain ⟨a,b,_,ne,_⟩ := three
  let P : Profile I A true := fun _ => tied A
  exact ne ((G P).antisymm rfl ((exactBallot P a b).mpr True.intro)
    ((exactBallot P b a).mpr True.intro))

def lexical : Rule Bool A true true := fun P => refineBy (P false) (P true)

theorem first_decides : Dictator (lexical (A := A)) false := fun _ _ _ h e => h e.1

theorem lexical_pareto : Pareto (lexical (A := A)) :=
  fun P x y h => first_decides x y P (h false)

theorem lexical_iia : IIA (lexical (A := A)) :=
  fun _ _ _ _ h => refine_over (h false) (h true)

/-- Three alternatives in the finite sensitivity tests. -/
inductive Candidate where
  | a | b | c
  deriving DecidableEq
open Candidate

theorem enough : Three Candidate := ⟨a,b,c,by decide⟩

def scored (x y z : Nat) : Ranking Candidate true :=
  Utility.induced Utility.naturals (fun | .a => x | .b => y | .c => z)

def abc := scored 2 1 0
def bca := scored 0 2 1
def cab := scored 1 0 2
def cba := scored 0 1 2
def acb := scored 2 0 1
def bac := scored 1 2 0

def two (r q : Ranking A t) : Profile Bool A t := fun j => if j then q else r

/-- The first voter changes indifference to b-over-a. Exactly the same
    voter still strictly supports a over b. Society reverses its judgment. -/
theorem lexical_test :
    Pareto (lexical (A := Candidate)) ∧ IIA (lexical (A := Candidate)) ∧
    Dictator (lexical (A := Candidate)) false ∧
    ¬ DirectedIIA (lexical (A := Candidate)) ∧
    (∀ i, ¬ Exact (lexical (A := Candidate)) i) := by
  let P := two (tied Candidate) abc
  let Q := two bac abc
  have agree : ∀ i, (P i).over a b ↔ (Q i).over a b := by
    intro i
    cases i <;> simp [P, Q, two, tied, over, abc, bac, scored, Utility.induced, Utility.naturals]
  have before : (lexical P).over a b := by
    simp [lexical, P, two, refineBy, tied, over, abc, scored, Utility.induced, Utility.naturals]
  have after : (lexical Q).over b a := by
    simp [lexical, Q, two, refineBy, over, abc, bac, scored, Utility.induced, Utility.naturals]
  refine ⟨lexical_pareto, lexical_iia, first_decides,
    fun d => asymm after ((d P Q a b agree).mp before), ?_⟩
  intro i ex
  cases i
  · exact before ((ex P b a).mpr True.intro)
  exact after ((ex Q a b).mpr (by
    simp [Q, two, abc, scored, Utility.induced, Utility.naturals]))

/-- Without Pareto, ignoring all votes and tying all candidates works. -/
theorem without_pareto :
    ∃ G : Rule Bool Candidate true true, DirectedIIA G ∧ ¬ Pareto G ∧ ∀ i, ¬ Dictator G i := by
  let G : Rule Bool Candidate true true := fun _ => tied Candidate
  let P : Profile Bool Candidate true := fun _ => abc
  have pref : ∀ i, (P i).over a b := by
    intro i
    simp [P, over, abc, scored, Utility.induced, Utility.naturals]
  exact ⟨G, (fun _ _ _ _ _ => Iff.rfl), fun u => u P a b pref True.intro,
    fun i d => d a b P (pref i) True.intro⟩

/-- With two alternatives only, social strict preference can require both
    voters to agree. A split vote yields indifference. -/
def binary : Rule Bool Bool true true := fun P => {
  ge x y := (P false).ge x y ∨ (P true).ge x y
  refl x := Or.inl ((P false).refl x)
  trans := by
    intro x y z xy yz
    have e : x = y ∨ y = z ∨ x = z := by cases x <;> cases y <;> cases z <;> decide
    rcases e with e | e | e
    · subst x; exact yz
    · subst z; exact xy
    · subst z; exact Or.inl ((P false).refl x)
  total := fun x y => ((P false).total x y).imp Or.inl Or.inl
  antisymm := by simp }

theorem binary_over (P : Profile Bool Bool true) (x y : Bool) :
    (binary P).over x y ↔ (P false).over x y ∧ (P true).over x y :=
  not_or

theorem two_alternatives :
    Pareto binary ∧ DirectedIIA binary ∧ (∀ i, ¬ Dictator binary i) := by
  refine ⟨fun P x y h => (binary_over P x y).mpr ⟨h false, h true⟩, ?_, ?_⟩
  · intro P Q x y h
    rw [binary_over, binary_over]
    exact and_congr (h false) (h true)
  let P : Profile Bool Bool true := fun i => place (tied Bool) true (i = true)
  have left : (P false).over false true := place_low (by decide) false (by decide)
  have right : (P true).over true false := place_high rfl false (by decide)
  intro i d
  cases i
  · exact asymm right ((binary_over _ _ _).mp (d false true P left)).2
  exact asymm left ((binary_over _ _ _).mp (d true false P right)).1

/-- Borda-like aggregation on total preorders, awarding one point per
    weakly lower option, including the option itself. On strict profiles
    this differs from ordinary Borda only by a constant. -/
def agenda := [a, b, c]
theorem covered (x : Candidate) : x ∈ agenda := by cases x <;> decide

noncomputable def borda : Rule Bool Candidate true true := fun P =>
  Utility.induced Utility.naturals (fun x =>
    Utility.count (P false) x agenda + Utility.count (P true) x agenda)

theorem borda_pareto : Pareto borda := by
  intro P x y h
  have f := Utility.count_strict (h false) agenda (covered x)
  have t' := Utility.count_strict (h true) agenda (covered x)
  exact Nat.not_le_of_lt (Nat.add_lt_add f t')

theorem without_iia :
    Pareto borda ∧ ¬ IIA borda ∧ ∀ i, ¬ Dictator borda i := by
  let P := two abc bca
  let Q := two acb bac
  have same : ∀ i, Agree (P i) (Q i) a b := by
    intro i
    cases i <;> simp [P, Q, two, Agree, over, abc, bca, acb, bac, scored,
      Utility.induced, Utility.naturals]
  have left : (borda P).over b a := by
    simp [borda, P, two, over, abc, bca, agenda, scored, Utility.count, Utility.induced,
      Utility.naturals]
  have right : (borda Q).over a b := by
    simp [borda, Q, two, over, acb, bac, agenda, scored, Utility.count, Utility.induced,
      Utility.naturals]
  refine ⟨borda_pareto, fun d => asymm left ((d P Q a b same).mpr right), ?_⟩
  intro i di
  cases i
  · exact asymm left (di a b P (by simp [P, two, over, abc, scored, Utility.induced,
      Utility.naturals]))
  exact asymm right (di b a Q (by simp [Q, two, over, bac, scored, Utility.induced,
    Utility.naturals]))

/-- Restrict each voter to one of two opposite strict rankings. -/
abbrev Allowed := {r : Ranking Candidate true // r = abc ∨ r = cba}
abbrev RestrictedProfile := Bool → Allowed

noncomputable def restricted (P : RestrictedProfile) : Ranking Candidate true := by
  classical
  exact if (P false).val = (P true).val then (P false).val else tied Candidate

theorem reversals (x y : Candidate) : abc.ge x y ∨ cba.ge x y := by
  cases x <;> cases y <;>
    simp [abc, cba, scored, Utility.induced, Utility.naturals]

theorem restricted_over (P : RestrictedProfile) (x y : Candidate) :
    (restricted P).over x y ↔ (P false).val.over x y ∧ (P true).val.over x y := by
  classical
  by_cases same : (P false).val = (P true).val
  · simp [restricted, same]
  have split : (P false).val.ge y x ∨ (P true).val.ge y x := by
    rcases (P false).property with e | e <;> rcases (P true).property with h | h
    · exact False.elim (same (e.trans h.symm))
    · rw [e, h]; exact reversals _ _
    · rw [e, h]; exact (reversals _ _).symm
    exact False.elim (same (e.trans h.symm))
  unfold restricted
  rw [ite_eq_right same]
  exact iff_of_false (fun e => e True.intro) (fun e => split.elim e.1 e.2)

theorem restricted_domain :
    (∀ (P : RestrictedProfile) x y, (∀ i, (P i).val.over x y) → (restricted P).over x y) ∧
    (∀ (P Q : RestrictedProfile) x y, (∀ i, (P i).val.over x y ↔ (Q i).val.over x y) →
      ((restricted P).over x y ↔ (restricted Q).over x y)) ∧
    (∀ i, ∃ (P : RestrictedProfile) (x y : Candidate),
      (P i).val.over x y ∧ ¬ (restricted P).over x y) := by
  refine ⟨fun P x y h => (restricted_over P x y).mpr ⟨h false, h true⟩, ?_, ?_⟩
  · intro P Q x y h
    rw [restricted_over, restricted_over]
    exact and_congr (h false) (h true)
  let P : RestrictedProfile := fun i =>
    if i then ⟨cba, Or.inr rfl⟩ else ⟨abc, Or.inl rfl⟩
  intro i
  cases i
  · refine ⟨P, a, b, ?_⟩
    rw [restricted_over]
    simp [P, over, abc, cba, scored, Utility.induced, Utility.naturals]
  refine ⟨P, b, a, ?_⟩
  rw [restricted_over]
  simp [P, over, abc, cba, scored, Utility.induced, Utility.naturals]

/-- When dropping an order condition we must define strict preference
    directly, including in the possibility of incomparability. -/
abbrev RelationRule (I : Type v) := Profile I Candidate true → Candidate → Candidate → Prop

def strict (R : RelationRule I) (P : Profile I Candidate true) (x y : Candidate) : Prop :=
  R P x y ∧ ¬ R P y x

def RawPareto (R : RelationRule I) : Prop :=
  ∀ (P : Profile I Candidate true) x y, (∀ i, (P i).over x y) → strict R P x y

def RawIIA (R : RelationRule I) : Prop :=
  ∀ (P Q : Profile I Candidate true) x y,
    (∀ i, Agree (P i) (Q i) x y) → (R P x y ↔ R Q x y)

def RawDictator (R : RelationRule I) (i : I) : Prop :=
  ∀ (P : Profile I Candidate true) x y, (P i).over x y → strict R P x y

def RawTotal (R : RelationRule I) : Prop :=
  ∀ P x y, R P x y ∨ R P y x

def RawTransitive (R : RelationRule I) : Prop :=
  ∀ P x y z, R P x y → R P y z → R P x z

theorem ge_same {p q : Ranking A t} {x y : A} (h : Agree p q x y) :
    p.ge x y ↔ q.ge x y :=
  (weak_iff_not_over _ _ _).trans ((not_congr h.2).trans (weak_iff_not_over _ _ _).symm)

/-- The intersection of two preorders is a preorder. -/
def consensus : RelationRule Bool := fun P x y => (P false).ge x y ∧ (P true).ge x y

theorem without_completeness :
    (∀ P x, consensus P x x) ∧ RawTransitive consensus ∧ RawPareto consensus ∧
    RawIIA consensus ∧ ¬ RawTotal consensus ∧ ∀ i, ¬ RawDictator consensus i := by
  let P := two abc cba
  have left : (P false).over a b := by
    simp [P, two, over, abc, scored, Utility.induced, Utility.naturals]
  have right : (P true).over b a := by
    simp [P, two, over, cba, scored, Utility.induced, Utility.naturals]
  have noAB : ¬ consensus P a b := fun e => right e.2
  have noBA : ¬ consensus P b a := fun e => left e.1
  refine ⟨fun Q x => ⟨(Q false).refl x, (Q true).refl x⟩, ?_, ?_, ?_,
    fun total => (total P a b).elim noAB noBA, ?_⟩
  · exact fun Q _ _ _ h k => ⟨(Q false).trans h.1 k.1, (Q true).trans h.2 k.2⟩
  · exact fun _ _ _ h => ⟨⟨weak (h false), weak (h true)⟩, fun e => h false e.1⟩
  · exact fun _ _ _ _ h => and_congr (ge_same (h false)) (ge_same (h true))
  intro i d
  cases i
  · exact noAB (d P a b left).1
  exact noBA (d P b a right).1

/-- Three voters share the same labels as the three alternatives. -/
def majority : RelationRule Candidate := fun P x y =>
  ((P a).ge x y ∧ (P b).ge x y) ∨ ((P a).ge x y ∧ (P c).ge x y) ∨
  ((P b).ge x y ∧ (P c).ge x y)

def condorcet : Profile Candidate Candidate true
  | a => abc
  | b => bca
  | c => cab

theorem cycle :
    strict majority condorcet a b ∧ strict majority condorcet b c ∧
    strict majority condorcet c a := by
  simp [strict, majority, condorcet, abc, bca, cab, scored, Utility.induced, Utility.naturals]

theorem without_transitivity :
    (∀ P x, majority P x x) ∧ RawTotal majority ∧ RawPareto majority ∧
    RawIIA majority ∧ ¬ RawTransitive majority ∧ ∀ i, ¬ RawDictator majority i := by
  refine ⟨fun P x => Or.inl ⟨(P a).refl x, (P b).refl x⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro P x y
    have ha := (P a).total x y
    have hb := (P b).total x y
    have hc := (P c).total x y
    unfold majority
    grind
  · intro P x y h
    refine ⟨Or.inl ⟨weak (h a), weak (h b)⟩, ?_⟩
    rintro (e | e | e)
    · exact h a e.1
    · exact h a e.1
    exact h b e.1
  · intro P Q x y h
    unfold majority
    rw [ge_same (h a), ge_same (h b), ge_same (h c)]
  · exact fun tr => cycle.2.2.2 (tr _ _ _ _ cycle.1.1 cycle.2.1.1)
  intro i d
  cases i
  · exact cycle.2.2.2 (d condorcet a c (by
      simp [over, condorcet, abc, scored, Utility.induced, Utility.naturals])).1
  · exact cycle.1.2 (d condorcet b a (by
      simp [over, condorcet, bca, scored, Utility.induced, Utility.naturals])).1
  exact cycle.2.1.2 (d condorcet c b (by
    simp [over, condorcet, cab, scored, Utility.induced, Utility.naturals])).1

end Examples

/-! ## Why the electorate must be finite

For countably many voters a free ultrafilter can aggregate every pairwise
comparison. This section constructs the required family from choice and
proves the counterexample. It assumes no existence theorem for filters.
-/
namespace Infinite
open Construction

abbrev Coalition := Nat → Prop
abbrev Family := Coalition → Prop

def Good (D : Family) : Prop :=
  ∀ L : List Coalition, (∀ p ∈ L, D p) → ∀ b : Nat, ∃ n, b < n ∧ ∀ p ∈ L, p n

def With (D : Family) (p : Coalition) : Family := fun q => D q ∨ q = p

def Available (D : Family) : Prop := ∃ p, ¬ D p ∧ Good (With D p)

noncomputable def extend (D : Family) : Family := by
  classical
  exact if e : Available D then With D (Classical.choose e) else D

theorem extends_family {D : Family} : Sub D (extend D) := by
  classical
  intro p h
  unfold extend
  split
  · exact Or.inl h
  exact h

theorem good_extension {D : Family} (h : Good D) : Good (extend D) := by
  unfold extend
  split
  · rename_i e
    exact (Classical.choose_spec e).2
  exact h

theorem covers_finite {C : Family → Prop} (stages : ∀ D, C D → Steps extend D)
    (some : ∃ D, C D) (L : List Coalition) (h : ∀ p ∈ L, join C p) :
    ∃ D, C D ∧ ∀ p ∈ L, D p := by
  induction L with
  | nil =>
    obtain ⟨D, hD⟩ := some
    exact ⟨D, hD, by simp⟩
  | cons p L ih =>
    obtain ⟨D, hD, hp⟩ := h p (by simp)
    obtain ⟨E, hE, rest⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases comparable_steps extends_family (stages D hD) (stages E hE) with de | ed
    · refine ⟨E, hE, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | qIn
      · exact de _ hp
      exact rest q qIn
    refine ⟨D, hD, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | qIn
    · exact hp
    exact ed _ (rest q qIn)

theorem good_stages {D : Family} (h : Steps extend D) : Good D := by
  induction h with
  | step _ ih => exact good_extension ih
  | @union C stages ih =>
    intro L h b
    by_cases some : ∃ D, C D
    · obtain ⟨D, hD, cover⟩ := covers_finite stages some L h
      exact ih D hD L cover b
    refine ⟨b + 1, Nat.lt_succ_self b, ?_⟩
    intro p hp
    obtain ⟨D, hD, _⟩ := h p hp
    exact False.elim (some ⟨D, hD⟩)

/-- A family maximal for the unbounded finite intersection property. -/
def large : Family := join (Steps extend)

theorem last_stage : Steps extend large := .union fun _ h => h

theorem free : Good large := good_stages last_stage

theorem maximal (p : Coalition) (h : Good (With large p)) : large p := by
  classical
  apply Classical.byContradiction
  intro no
  have e : Available large := ⟨p, no, h⟩
  apply (Classical.choose_spec e).1
  refine ⟨extend large, .step last_stage, ?_⟩
  unfold extend
  rw [dite_eq_left e]
  exact Or.inr rfl

theorem join_criterion (p : Coalition) (h : ∀ L : List Coalition,
    (∀ q ∈ L, large q) → ∀ b : Nat, ∃ n, b < n ∧ (∀ q ∈ L, q n) ∧ p n) : large p := by
  classical
  apply maximal
  intro L hs b
  let M := L.filter (fun q => decide (large q))
  have orig : ∀ q ∈ M, large q := by
    intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  obtain ⟨n, hn, old, fresh⟩ := h M orig b
  refine ⟨n, hn, ?_⟩
  intro q hq
  rcases hs q hq with prev | eq
  · exact old q (List.mem_filter.mpr ⟨hq, decide_eq_true prev⟩)
  exact eq.symm ▸ fresh

/-- Every coalition forced by finitely many large coalitions beyond a
    bound is itself large. This yields closure and all cofinite sets. -/
theorem forced {p : Coalition} (L : List Coalition) (hs : ∀ q ∈ L, large q)
    (b : Nat) (h : ∀ n, b < n → (∀ q ∈ L, q n) → p n) : large p := by
  apply join_criterion
  intro M hm c
  have all : ∀ q ∈ L ++ M, large q := by
    intro q hq
    exact (List.mem_append.mp hq).elim (hs q) (hm q)
  obtain ⟨n, hn, sat⟩ := free (L ++ M) all (max b c)
  refine ⟨n, by omega, fun q hq => sat q (List.mem_append.mpr (Or.inr hq)), ?_⟩
  exact h n (by omega) fun q hq => sat q (List.mem_append.mpr (Or.inl hq))

theorem complement {p : Coalition} (no : ¬ large p) : large (fun i => ¬ p i) := by
  classical
  apply Classical.byContradiction
  intro other
  apply no
  apply join_criterion
  intro L hs b
  apply Classical.byContradiction
  intro noSolution
  exact other (forced L hs b (fun n bound sat h => noSolution ⟨n,bound,sat,h⟩))

theorem meet {p q r : Coalition} (hp : large p) (hq : large q)
    (h : ∀ n, p n → q n → r n) : large r := by
  apply forced [p,q] _ 0
  · intro n _ sat
    exact h n (sat p (by simp)) (sat q (by simp))
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  exact ha.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq)

theorem somewhere {p : Coalition} (h : large p) (b : Nat) : ∃ n, b < n ∧ p n := by
  obtain ⟨n, hn, sat⟩ := free [p] (by simpa) b
  exact ⟨n, hn, sat p (by simp)⟩

/-- The social preorder follows a comparison exactly when the voters
    supporting that weak comparison form a large coalition. -/
def aggregate : Rule Nat A t t := fun P => {
  ge x y := large (fun i => (P i).ge x y)
  refl := fun x => forced [] (by simp) 0 fun n _ _ => (P n).refl x
  trans := fun h k => meet h k fun n xy yz => (P n).trans xy yz
  total := by
    intro x y
    by_cases pos : large (fun i => (P i).ge x y)
    · exact Or.inl pos
    exact Or.inr (meet (complement pos) (complement pos)
      fun n no _ => ((P n).total x y).resolve_left no)
  antisymm := by
    intro strict x y h k
    have equality : large (fun _ => x = y) := meet h k fun n xy yx => (P n).antisymm strict xy yx
    obtain ⟨_, _, eq⟩ := somewhere equality 0
    exact eq }

theorem pareto : Pareto (aggregate (A := A) (t := t)) := by
  intro P x y h opp
  obtain ⟨n, _, bad⟩ := somewhere opp 0
  exact h n bad

theorem directed : DirectedIIA (aggregate (A := A) (t := t)) := by
  intro P Q x y h
  have eq : (fun i => (P i).ge y x) = (fun i => (Q i).ge y x) :=
    funext fun i => propext ((weak_iff_not_over _ _ _).trans
      ((not_congr (h i)).trans (weak_iff_not_over _ _ _).symm))
  exact not_congr (Iff.of_eq (congrArg large eq))

theorem no_dictator (three : Three A) (i : Nat) : ¬ Dictator (aggregate (A := A) (t := t)) i := by
  obtain ⟨x, y, _, xy, _⟩ := three
  let P : Profile Nat A t := fun j => place (ballot A t) x (j = i)
  intro d
  have chosen := d x y P (place_high rfl y (Ne.symm xy))
  apply chosen
  apply forced [] (by simp) i
  intro j higher _
  exact weak (place_low (Nat.ne_of_gt higher) y (Ne.symm xy))

theorem countably_infinite : ¬ FiniteVoters Nat := by
  rintro ⟨L, cover⟩
  have bound : ∀ M : List Nat, ∃ b, ∀ i ∈ M, i < b := by
    intro M
    induction M with
    | nil => exact ⟨0, by simp⟩
    | cons j M ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max (j+1) b, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with h | h
      · omega
      have := hb i h
      omega
  obtain ⟨b, hb⟩ := bound L
  exact Nat.lt_irrefl b (hb b (cover b))

theorem without_finiteness (three : Three A) (ties : Bool) :
    ¬ FiniteVoters Nat ∧ ∃ G : Rule Nat A ties ties,
      Pareto G ∧ DirectedIIA G ∧ (∀ i, ¬ Dictator G i) :=
  ⟨countably_infinite, aggregate, pareto, directed, no_dictator three⟩

end Infinite

/-! ## Source-facing statements

The next two sections express the results using the representations in the
AFP development. The first uses ordered real scores defined by Dedekind
cuts. The second accepts a raw function on profiles of binary relations and
only requires its laws on admissible profiles.
-/
namespace Utility

/-- A Dedekind real as a nonempty, proper, downward-closed subset of the
    rationals with no greatest element. Only its order is needed. -/
structure Cut where
  below : Rat → Prop
  inhabited : ∃ x, below x
  proper : ∃ x, ¬ below x
  lower : ∀ {p q}, p ≤ q → below q → below p
  rounded : ∀ {p}, below p → ∃ q, p < q ∧ below q

instance : LT Cut where
  lt x y := ∃ q, y.below q ∧ ¬ x.below q

def cutOrder : Ranking Cut false where
  ge x y := ∀ q, y.below q → x.below q
  refl := fun _ _ h => h
  trans := fun xy yz q h => xy q (yz q h)
  total := by
    intro x y
    by_cases h : ∀ q, y.below q → x.below q
    · exact Or.inl h
    right
    intro r xr
    apply Classical.byContradiction
    intro no
    apply h
    intro q yq
    rcases Rat.le_total (a := q) (b := r) with qr | rq
    · exact x.lower qr xr
    exact False.elim (no (y.lower rq yq))
  antisymm := by
    intro _ x y xy yx
    have eq : x.below = y.below := funext fun q => propext ⟨yx q, xy q⟩
    cases x
    cases y
    congr

theorem cut_over (x y : Cut) : cutOrder.over x y ↔ y < x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    exact h fun q xq => Classical.byContradiction fun yq => no ⟨q, xq, yq⟩
  rintro ⟨q, xq, yq⟩ sub
  exact yq (sub q xq)

def natCut (n : Nat) : Cut where
  below x := x < n
  inhabited := by
    refine ⟨(n : Rat) - 1, ?_⟩
    rw [Rat.sub_lt_iff]
    have h := (Rat.add_lt_add_left (c := (n:Rat))).mpr (by decide : (0:Rat) < 1)
    rw [Rat.add_zero] at h
    exact h
  proper := ⟨n, Rat.lt_irrefl⟩
  lower := by
    intro p q pq qn
    exact Rat.not_le.mp fun np => (Rat.not_le.mpr qn) (Rat.le_trans np pq)
  rounded := by
    intro p pn
    have two : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
    refine ⟨(p + n) / 2, ?_, ?_⟩
    · rw [Rat.lt_div_iff (by decide : (0 : Rat) < 2), two,
        Rat.mul_add, Rat.mul_one, Rat.add_lt_add_left]
      exact pn
    rw [Rat.div_lt_iff (by decide : (0 : Rat) < 2), two,
      Rat.mul_add, Rat.mul_one, Rat.add_lt_add_right]
    exact pn

def reals : Scale Cut where
  order := cutOrder
  label := natCut
  faithful := by
    intro n m
    constructor
    · intro sub
      apply Nat.le_of_not_lt
      intro nm
      exact Rat.lt_irrefl (sub n (Rat.natCast_lt_natCast.mpr nm))
    intro mn q qm
    exact Rat.not_le.mp fun nq =>
      (Rat.not_le.mpr qm) (Rat.le_trans (Rat.natCast_le_natCast.mpr mn) nq)

/-- Same form as Arrow_Utility's locale and dictator conclusion. The
    `<` relation is strict inclusion of rational cuts. -/
theorem real_arrow (three : Three A) (finite : FiniteVoters I)
    (agenda : ∃ L : List A, ∀ x, x ∈ L) (G : Method I A Cut)
    (u : ∀ (P : Scores I A Cut) a b, (∀ i, P i a < P i b) → G P a < G P b)
    (ii : ∀ (P Q : Scores I A Cut) a b, (∀ i, P i a < P i b ↔ Q i a < Q i b) →
      (G P a < G P b ↔ G Q a < G Q b)) :
    ∃ i, ∀ (P : Scores I A Cut) a b, P i a < P i b → G P a < G P b := by
  have par : Unanimity reals G := by
    intro P x y h
    exact (cut_over _ _).mpr (u P y x fun i => (cut_over _ _).mp (h i))
  have d : Directed reals G := by
    intro P Q x y h
    apply (cut_over _ _).trans
    apply Iff.trans _ (cut_over _ _).symm
    exact ii P Q y x fun i => (cut_over _ _).symm.trans ((h i).trans (cut_over _ _))
  obtain ⟨i, di⟩ := arrow_utility three finite agenda par d
  exact ⟨i, fun P a b h => (cut_over _ _).mp (di P b a ((cut_over _ _).mpr h))⟩

/-- Under directed IIA, preserving all strict comparisons also reflects
    them. The numerical values themselves need not be equal. -/
theorem real_exact (three : Three A) (finite : FiniteVoters I)
    (agenda : ∃ L : List A, ∀ x, x ∈ L) (G : Method I A Cut)
    (u : ∀ (P : Scores I A Cut) a b, (∀ i, P i a < P i b) → G P a < G P b)
    (ii : ∀ (P Q : Scores I A Cut) a b, (∀ i, P i a < P i b ↔ Q i a < Q i b) →
      (G P a < G P b ↔ G Q a < G Q b)) :
    ∃ i, ∀ (P : Scores I A Cut) a b, G P a < G P b ↔ P i a < P i b := by
  classical
  obtain ⟨i, di⟩ := real_arrow three finite agenda G u ii
  refine ⟨i, ?_⟩
  intro P a b
  refine ⟨fun h => ?_, di P a b⟩
  have ne : b ≠ a := fun e => different ((cut_over _ _).mpr h) (congrArg (G P) e)
  apply Classical.byContradiction
  intro no
  let Q : Scores I A Cut := fun j x =>
    if j = i then (if x = a then natCut 1 else natCut 0) else P j x
  have rev : Q i b < Q i a := by
    simp only [Q, ite_true, ite_eq_right ne]
    exact (cut_over _ _).mp (fun le => (by decide : ¬ 1 ≤ (0 : Nat)) ((reals.faithful 0 1).mp le))
  have same : ∀ j, P j a < P j b ↔ Q j a < Q j b := by
    intro j
    by_cases e : j = i
    · subst j
      exact iff_of_false no (fun pos => asymm ((cut_over _ _).mpr pos) ((cut_over _ _).mpr rev))
    simp [Q, e]
  exact asymm ((cut_over _ _).mpr ((ii P Q a b same).mp h)) ((cut_over _ _).mpr (di Q b a rev))

end Utility

namespace Relational

abbrev Relation (A : Type u) := A → A → Prop
abbrev Reports (I : Type v) (A : Type u) := I → Relation A

/-- As in the source, L a b means a ranks strictly *below* b. -/
structure Lin (L : Relation A) : Prop where
  irrefl : ∀ a, ¬ L a a
  trans : ∀ {a b c}, L a b → L b c → L a c
  total : ∀ a b, a ≠ b → L a b ∨ L b a

def Prof (P : Reports I A) : Prop := ∀ i, Lin (P i)

def SWF (G : Reports I A → Relation A) : Prop := ∀ P, Prof P → Lin (G P)

def Unanimity (G : Reports I A → Relation A) : Prop :=
  ∀ P, Prof P → ∀ a b, (∀ i, P i a b) → G P a b

def Independent (G : Reports I A → Relation A) : Prop :=
  ∀ P Q, Prof P → Prof Q → ∀ a b, (∀ i, P i a b ↔ Q i a b) → (G P a b ↔ G Q a b)

def fromLin {L : Relation A} (h : Lin L) : Ranking A false where
  ge x y := x = y ∨ L y x
  refl x := Or.inl rfl
  trans := by
    intro x y z xy yz
    rcases xy with rfl | yx
    · exact yz
    rcases yz with rfl | zy
    · exact Or.inr yx
    exact Or.inr (h.trans zy yx)
  total := by
    intro x y
    by_cases eq : x = y
    · exact Or.inl (Or.inl eq)
    exact (h.total y x (Ne.symm eq)).imp Or.inr Or.inr
  antisymm := by
    intro _ x y xy yx
    rcases xy with eq | l
    · exact eq
    rcases yx with eq | r
    · exact eq.symm
    exact False.elim (h.irrefl y (h.trans l r))

def rel (r : Ranking A false) : Relation A := fun a b => r.over b a

theorem rel_lin (r : Ranking A false) : Lin (rel r) where
  irrefl _ h := h (r.refl _)
  trans := fun h k => chain k h
  total := by
    intro x y xy
    rcases Classical.em (r.over x y) with pos | neg
    · exact Or.inr pos
    exact Or.inl ((Neutral.opposite _ xy).mpr neg)

theorem from_lin_over {L : Relation A} (h : Lin L) (a b : A) :
    (fromLin h).over b a ↔ L a b := by
  constructor
  · intro ab
    exact (h.total a b (Ne.symm (different ab))).resolve_right (fun e => ab (Or.inr e))
  rintro ab (eq | ba)
  · subst b
    exact h.irrefl a ab
  exact h.irrefl a (h.trans ab ba)

theorem round_trip {L : Relation A} (h : Lin L) : rel (fromLin h) = L :=
  funext fun a => funext fun b => propext (from_lin_over h a b)

def encode (P : Profile I A false) : Reports I A := fun i => rel (P i)

theorem eligible (P : Profile I A false) : Prof (encode P) := fun i => rel_lin (P i)

def lift {G : Reports I A → Relation A} (h : SWF G) : Rule I A false false :=
  fun P => fromLin (h (encode P) (eligible P))

/-- Raw strict linear orders and an unrestricted function on relations,
    with hypotheses and conclusion confined to admissible profiles. -/
theorem order_arrow (three : Three A) (finite : FiniteVoters I)
    (G : Reports I A → Relation A) (h : SWF G) (u : Unanimity G) (d : Independent G) :
    ∃ i, ∀ P, Prof P → G P = P i := by
  have par : Pareto (lift h) := by
    intro P x y pref
    exact (from_lin_over _ y x).mpr (u _ (eligible P) y x pref)
  have ii : DirectedIIA (lift h) := by
    intro P Q x y same
    exact (from_lin_over _ y x).trans
      ((d _ _ (eligible P) (eligible Q) y x same).trans (from_lin_over _ y x).symm)
  obtain ⟨i, dictator⟩ := Neutral.arrow_order three finite par ii
  refine ⟨i, ?_⟩
  intro P vp
  let Q : Profile I A false := fun j => fromLin (vp j)
  have back : encode Q = P := funext fun j => round_trip (vp j)
  calc
    G P = G (encode Q) := congrArg G back.symm
    _ = rel (lift h Q) := (round_trip (h _ (eligible Q))).symm
    _ = rel (Q i) := congrArg rel (dictator Q)
    _ = P i := round_trip (vp i)

theorem unique_order_arrow (three : Three A) (finite : FiniteVoters I)
    (G : Reports I A → Relation A) (h : SWF G) (u : Unanimity G) (d : Independent G) :
    ∃ i, (∀ P, Prof P → G P = P i) ∧
      ∀ j, (∀ P, Prof P → G P = P j) → j = i := by
  obtain ⟨i, di⟩ := order_arrow three finite G h u d
  have criterion : ∀ k, (∀ P, Prof P → G P = P k) → Dictator (lift h) k := by
    intro k dk x y P pref
    apply (from_lin_over _ y x).mpr
    rw [dk _ (eligible P)]
    exact pref
  exact ⟨i, di, fun j dj => unique_dictator three (criterion j dj) (criterion i di)⟩

noncomputable def change (P : Reports I A) (i : I) (L : Relation A) : Reports I A := by
  classical
  exact fun j => if j = i then L else P j

def Manipulable (f : Reports I A → A) : Prop :=
  ∃ P, Prof P ∧ ∃ i, ∃ L, Lin L ∧ P i (f P) (f (change P i L))

theorem change_agreement (P : Profile I A false) (i : I) (r : Ranking A false) :
    encode (Choice.report P i r) = change (encode P) i (rel r) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [encode, change, Choice.report]
  simp [encode, change, Choice.report, e]

/-- The source's strategy-proofness and surjectivity premises refer only
    to profiles of strict linear orders. -/
theorem gibbard_satterthwaite (three : Three A) (finite : FiniteVoters I)
    (nonempty : Nonempty I) (f : Reports I A → A) (safe : ¬ Manipulable f)
    (onto : ∀ a, ∃ P, Prof P ∧ a = f P) :
    ∃ i, ∀ P, Prof P → ∀ a, a ≠ f P → P i a (f P) := by
  let g : Choice.Election I A := fun P => f (encode P)
  have valid : ¬ Choice.Manipulable g := by
    rintro ⟨P, i, r, good⟩
    refine safe ⟨encode P, eligible P, i, rel r, rel_lin r, ?_⟩
    rw [← change_agreement]
    exact good
  have full : Choice.Onto g := by
    intro a
    obtain ⟨P, hp, win⟩ := onto a
    let Q : Profile I A false := fun j => fromLin (hp j)
    have back : encode Q = P := funext fun j => round_trip (hp j)
    exact ⟨Q, (congrArg f back).trans win.symm⟩
  obtain ⟨i, di⟩ := Choice.gibbard_satterthwaite three finite nonempty valid full
  refine ⟨i, ?_⟩
  intro P hp a ne
  let Q : Profile I A false := fun j => fromLin (hp j)
  have back : encode Q = P := funext fun j => round_trip (hp j)
  have win : g Q = f P := congrArg f back
  apply (from_lin_over (hp i) a (f P)).mp
  rw [← win]
  exact di Q a (fun eq => ne (eq.trans win))

end Relational

/-! ## How much freedom remains on the dictator's ties?

This additional characterization separates ordinary from directed IIA.
For ordinary IIA, the second stage is an arbitrary independent ranking
rule ignoring the first voter. The second stage has no Pareto premise.
-/
namespace TieBreaking
open Examples

variable {G R S : Rule I A true s} {i : I}

def Ignores (R : Rule I A true s) (i : I) : Prop :=
  ∀ P Q, (∀ j, j ≠ i → P j = Q j) → R P = R Q

noncomputable def abstain (P : Profile I A true) (i : I) : Profile I A true := by
  classical
  exact fun j => if j = i then tied A else P j

noncomputable def residual (G : Rule I A true s) (i : I) : Rule I A true s :=
  fun P => G (abstain P i)

def Refines (G : Rule I A true s) (i : I) (R : Rule I A true s) : Prop :=
  ∀ P, G P = refineBy (P i) (R P)

theorem unaffected (G : Rule I A true s) (i : I) : Ignores (residual G i) i := by
  intro P Q same
  apply congrArg G
  funext j
  by_cases eq : j = i
  · subst j
    simp [abstain]
  simp [abstain, eq, same j eq]

theorem residual_iia (iia : IIA G) (i : I) : IIA (residual G i) := by
  intro P Q x y h
  apply iia
  intro j
  by_cases eq : j = i
  · subst j
    simp [abstain, Agree]
  simp only [abstain, ite_eq_right eq]
  exact h j

theorem reconstruct (iia : IIA G) (di : Dictator G i) : Refines G i (residual G i) := by
  intro P
  apply ranking_ext
  intro x y
  by_cases xy : (P i).ge x y
  · by_cases yx : (P i).ge y x
    · have same : ∀ j, Agree (P j) (abstain P i j) y x := by
        intro j
        by_cases eq : j = i
        · subst j
          simp [Agree, over, xy, yx, abstain, tied]
        simp [abstain, eq, Agree]
      have original : (G P).ge x y ↔ (residual G i P).ge x y :=
        (weak_iff_not_over _ _ _).trans
          ((not_congr (iia P (abstain P i) y x same)).trans (weak_iff_not_over _ _ _).symm)
      exact ⟨fun h => ⟨xy, fun _ => original.mp h⟩, fun h => original.mpr (h.2 yx)⟩
    exact iff_of_true (weak (di x y P yx)) ⟨xy, fun h => False.elim (yx h)⟩
  exact iff_of_false (di y x P xy) (fun h => xy h.1)

theorem primary (fit : Refines G i R) : Dictator G i := by
  intro x y P h
  rw [fit P]
  exact fun e => h e.1

theorem compose (fit : Refines G i R) (ii : IIA R) : Pareto G ∧ IIA G := by
  refine ⟨fun P x y h => primary fit x y P (h i), ?_⟩
  intro P Q x y h
  rw [fit P, fit Q]
  exact refine_over (h i) ⟨ii P Q x y h, ii P Q y x (fun j => (h j).flip)⟩

theorem recover (fit : Refines G i R) (ign : Ignores R i) : residual G i = R := by
  funext P
  have same : R (abstain P i) = R P := ign _ _ fun j ne => by simp [abstain, ne]
  unfold residual
  rw [fit, same]
  apply ranking_ext
  intro x y
  simp [refineBy, abstain, tied]

/-- Complete characterization for unrestricted total-preorder ballots.
    Social ties are optional. -/
theorem characterize (three : Three A) (finite : FiniteVoters I) :
    Pareto G ∧ IIA G ↔ ∃ i R, IIA R ∧ Ignores R i ∧ Refines G i R := by
  constructor
  · rintro ⟨u, d⟩
    obtain ⟨j, dj⟩ := arrow three finite u d
    exact ⟨j, residual G j, residual_iia d j, unaffected G j, reconstruct d dj⟩
  rintro ⟨_, _, d, _, fit⟩
  exact compose fit d

theorem unique_decomposition (three : Three A) {j : I}
    (fit : Refines G i R) (ign : Ignores R i) (fit' : Refines G j S) (ign' : Ignores S j) :
    i = j ∧ R = S := by
  have eq := unique_dictator three (primary fit) (primary fit')
  subst j
  exact ⟨rfl, (recover fit ign).symm.trans (recover fit' ign')⟩

theorem characterize_directed (three : Three A) (finite : FiniteVoters I) :
    Pareto G ∧ DirectedIIA G ↔ ∃ i, Exact G i := by
  constructor
  · exact fun h => arrow_directed three finite h.1 h.2
  rintro ⟨j, exactness⟩
  have equiv : ∀ P x y, (G P).over x y ↔ (P j).over x y :=
    fun P x y => not_congr (exactness P y x)
  exact ⟨fun P x y h => (equiv P x y).mpr (h j),
    fun P Q x y h => (equiv P x y).trans ((h j).trans (equiv Q x y).symm)⟩

end TieBreaking

/-! ## Arrow's 1950 conditions

Reconstruction, *A Difficulty in the Concept of Social Welfare*, Part III,
Conditions 2–5 and Part IV, Consequence 1. Unrestricted domain is built into
the profile type. A choice from a feasible menu is its set of maxima.
-/
namespace Historical

variable {G : Rule I A true true}

def Chosen (r : Ranking A true) (menu : A → Prop) (x : A) : Prop :=
  menu x ∧ ∀ y, menu y → r.ge x y

def MenuIIA (G : Rule I A true true) : Prop :=
  ∀ (P Q : Profile I A true) (menu : A → Prop),
    (∀ i x y, menu x → menu y → ((P i).ge x y ↔ (Q i).ge x y)) →
    ∀ x, Chosen (G P) menu x ↔ Chosen (G Q) menu x

def Rise (r q : Ranking A true) (x : A) : Prop :=
  (∀ y, r.over x y → q.over x y) ∧
  (∀ y, r.ge x y → q.ge x y) ∧
  ∀ a b, a ≠ x → b ≠ x → (r.ge a b ↔ q.ge a b)

def Positive (G : Rule I A true true) : Prop :=
  ∀ P Q x y, (∀ i, Rise (P i) (Q i) x) → (G P).over x y → (G Q).over x y

def Imposed (G : Rule I A true true) : Prop := ∃ x y, x ≠ y ∧ ∀ P, (G P).ge x y

theorem chosen_pair (r : Ranking A true) (x y : A) :
    Chosen r (Choice.pair x y) y ↔ r.ge y x := by
  refine ⟨fun h => h.2 x (Or.inl rfl), fun h => ⟨Or.inr rfl, ?_⟩⟩
  rintro z (rfl | rfl)
  · exact h
  exact r.refl _

theorem menu_equivalence : MenuIIA G ↔ IIA G := by
  constructor
  · intro menus P Q x y same
    have res : ∀ i a b, Choice.pair x y a → Choice.pair x y b →
        ((P i).ge a b ↔ (Q i).ge a b) := by
      rintro i a b (rfl | rfl) (rfl | rfl)
      · exact iff_of_true ((P i).refl _) ((Q i).refl _)
      · exact Examples.ge_same (same i)
      · exact Examples.ge_same (same i).flip
      exact iff_of_true ((P i).refl _) ((Q i).refl _)
    exact not_congr ((chosen_pair _ _ _).symm.trans
      ((menus P Q (Choice.pair x y) res y).trans (chosen_pair _ _ _)))
  intro ii P Q S h x
  apply and_congr_right
  intro hx
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro hy
  have agree : ∀ i, Agree (P i) (Q i) y x :=
    fun i => ⟨not_congr (h i x y hx hy), not_congr (h i y x hy hx)⟩
  exact (weak_iff_not_over _ _ _).trans
    ((not_congr (ii P Q y x agree)).trans (weak_iff_not_over _ _ _).symm)

theorem raise_top (r : Ranking A true) (x : A) : Rise r (place r x True) x := by
  refine ⟨fun y h => place_high True.intro y (Ne.symm (different h)), ?_, ?_⟩
  · intro y _
    by_cases eq : y = x
    · subst y; exact refl _ _
    exact weak (place_high True.intro y eq)
  intro a b ha hb
  exact (Examples.ge_same (place_rest ha hb)).symm

theorem consequence_one (nonempty : Nonempty I) (rise : Positive G)
    (ii : MenuIIA G) (free : ¬ Imposed G) : Pareto G := by
  intro P x y all
  obtain ⟨j⟩ := nonempty
  have ne := Ne.symm (different (all j))
  obtain ⟨Q, pref⟩ : ∃ Q, (G Q).over x y := by
    apply Classical.byContradiction
    intro no
    exact free ⟨y, x, ne, fun Q => Classical.byContradiction fun h => no ⟨Q, h⟩⟩
  let R : Profile I A true := fun i => place (Q i) x True
  have win : (G R).over x y := rise Q R x y (fun i => raise_top (Q i) x) pref
  exact ((menu_equivalence.mp ii) R P x y
    (fun i => Agree.of_over (place_high True.intro y ne) (all i))).mp win

/-- The imposed-or-dictatorial conclusion, for an unrestricted domain. -/
theorem possibility (three : Three A) (finite : FiniteVoters I) (nonempty : Nonempty I)
    (rise : Positive G) (ii : MenuIIA G) : Imposed G ∨ ∃ i, Dictator G i := by
  by_cases imposed : Imposed G
  · exact Or.inl imposed
  exact Or.inr (arrow three finite (consequence_one nonempty rise ii imposed)
    (menu_equivalence.mp ii))

open Examples Examples.Candidate

theorem original_case {H : Rule Bool Candidate true true}
    (rise : Positive H) (ii : MenuIIA H) (free : ¬ Imposed H) (no : ∀ i, ¬ Dictator H i) : False := by
  have voters : FiniteVoters Bool := ⟨[false,true], by intro i; cases i <;> decide⟩
  obtain ⟨i, d⟩ := (possibility enough voters ⟨false⟩ rise ii).resolve_left free
  exact no i d

/-- A reverse tie-break illustrates why positive association adds content
    even for a Pareto rule satisfying ordinary independence. -/
def reversed (r : Ranking A true) : Ranking A true where
  ge x y := r.ge y x
  refl := r.refl
  trans := fun h k => r.trans k h
  total := fun x y => r.total y x
  antisymm := by simp

def reverseTie : Rule Bool A true true := fun P => refineBy (P false) (reversed (P true))

theorem pareto_does_not_give_positive :
    Pareto (reverseTie (A := Candidate)) ∧ MenuIIA (reverseTie (A := Candidate)) ∧
    ¬ Positive (reverseTie (A := Candidate)) := by
  refine ⟨fun _ _ _ h e => h false e.1,
    menu_equivalence.mpr (fun _ _ _ _ h => refine_over (h false) (h true).flip), ?_⟩
  let P := two (tied Candidate) bac
  let Q := two (tied Candidate) (place bac a True)
  have improved : ∀ i, Rise (P i) (Q i) a := by
    intro i
    cases i
    · exact ⟨fun _ h => h, fun _ h => h, fun _ _ _ _ => Iff.rfl⟩
    exact raise_top bac a
  have initial : (reverseTie P).over a b := by
    simp [reverseTie, P, two, refineBy, reversed, tied, over, bac, scored,
      Utility.induced, Utility.naturals]
  have lose : (reverseTie Q).ge b a :=
    ⟨True.intro, fun _ => weak (place_high True.intro b (by decide))⟩
  exact fun pos => pos P Q a b improved initial lose

end Historical
end Reconstruction

end Philosophy.Arguments.SocialChoice
end
