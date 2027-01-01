module

public import Philosophy.Arguments.Ontological.PropertyRanges

@[expose] public section
namespace Philosophy.Arguments.Ontological

/-! Extra hypotheses about admissibility, not an attribution to Scott.
The occurrence predicate E may vary. The sentence s can be arbitrary. -/
namespace Guards
open ScottKB ScottKB.Varying ScottKB.Admissible PropertyRanges

variable {W I : Type} {R : Access W} {P : Positive W I}
  {L : Domain W I} {E H : Property W I} {s : Sentence W}

def mask (H : Property W I) (s : Sentence W) : Property W I :=
  fun x w => H x w ∧ s w

def stable (R : Access W) (s : Sentence W) : Prop :=
  ∀ w v, R w v → (s w ↔ s v)

-- A single conjunction suffices in the direction in which the guard covers
-- the starting witness. No request for the same individual at the other end.
theorem covered (sc : Postulates L E R P) (ok : L (mask H s))
    {w v : W} (edge : R w v) {x y : I} (gx : god L P x w)
    (ey : E y v) (gy : god L P y v) (hx : H x w) (sw : s w) : s v :=
  ((essential sc gx).2 _ ok ⟨hx,sw⟩ v edge y ey gy).2

-- Choose the side at the source, not a common side in advance.
theorem paired (sc : Postulates L E R P) (sym : B R)
    (yes : L (mask H s)) (no : L (mask (neg H) s)) : stable R s := by
  have pass : ∀ w v, R w v → s w → s v := by
    intro w v edge sw
    obtain ⟨x,_,gx⟩ := necessary sc sym v w (sym w v edge)
    obtain ⟨y,ey,gy⟩ := necessary sc sym w v edge
    by_cases hx : H x w
    · exact covered sc yes edge gx ey gy hx sw
    · exact covered sc no edge gx ey gy hx sw
  exact fun w v edge => ⟨pass w v edge, pass v w (sym w v edge)⟩

-- Ordinary complementation is enough to supply the other guard, provided
-- restriction to this sentence is allowed for all admitted guards.
theorem closure (sc : Postulates L E R P) (sym : B R) (member : L H)
    (restrict : ∀ p, L p → L (mask p s)) : stable R s :=
  paired sc sym (restrict H member) (restrict (neg H) (sc.complements H member))

-- Exact semantic cost on a chosen row. The guard may vary where s fails.
theorem row_iff (R : Access W) (a : W → I) (H : Property W I) (s : Sentence W) :
    (Along R a (mask H s) ∧ Along R a (mask (neg H) s)) ↔
    stable R s ∧ ∀ w v, R w v → s w → (H (a w) w ↔ H (a v) v) := by
  constructor
  · rintro ⟨yes,no⟩
    have agree : stable R s := by
      intro w v e
      constructor
      · intro sw
        by_cases hw : H (a w) w
        · exact ((yes w v e).mp ⟨hw,sw⟩).2
        · exact ((no w v e).mp ⟨hw,sw⟩).2
      · intro sv
        by_cases hv : H (a v) v
        · exact ((yes w v e).mpr ⟨hv,sv⟩).2
        · exact ((no w v e).mpr ⟨hv,sv⟩).2
    exact ⟨agree, fun w v e sw =>
      ⟨fun hw => ((yes w v e).mp ⟨hw,sw⟩).1,
       fun hv => ((yes w v e).mpr ⟨hv,(agree w v e).mp sw⟩).1⟩⟩
  · rintro ⟨same,guard⟩
    constructor
    · intro w v e
      exact ⟨fun h => ⟨(guard w v e h.2).mp h.1,(same w v e).mp h.2⟩,
        fun h => ⟨(guard w v e ((same w v e).mpr h.2)).mpr h.1,(same w v e).mpr h.2⟩⟩
    · intro w v e
      exact ⟨fun h => ⟨(not_congr (guard w v e h.2)).mp h.1,(same w v e).mp h.2⟩,
        fun h => ⟨(not_congr (guard w v e ((same w v e).mpr h.2))).mpr h.1,
          (same w v e).mpr h.2⟩⟩

-- Extension asks whether some range and positivity interpretation can meet
-- the postulates while including the seed and these two particular masks.
def extend (seed : Domain W I) (H : Property W I) (s : Sentence W)
    (R : Access W) : Prop :=
  ∃ (L : Domain W I) (P : Positive W I), Postulates L everywhere R P ∧
    (∀ p, seed p → L p) ∧ L (mask H s) ∧ L (mask (neg H) s)

theorem extension_iff (seed : Domain W I) (H : Property W I) (s : Sentence W)
    (sym : B R) : extend seed H s R ↔
    stable R s ∧ Serial R ∧ ∃ a : W → I,
      (∀ p, seed p → Along R a p) ∧
      ∀ w v, R w v → s w → (H (a w) w ↔ H (a v) v) := by
  constructor
  · rintro ⟨_,_,sc,inc,yes,no⟩
    obtain ⟨a,along⟩ := choose_row sc sym
    obtain ⟨same,guard⟩ := (row_iff R a H s).mp ⟨along _ yes,along _ no⟩
    exact ⟨same,serial sc,a,fun p hp => along p (inc p hp),guard⟩
  · rintro ⟨same,sr,a,inc,guard⟩
    exact ⟨_,_,along_model a sr,inc,(row_iff R a H s).mpr ⟨same,guard⟩⟩

theorem admitted_iff (seed : Domain W I) (inSeed : seed H) (sym : B R) :
    extend seed H s R ↔ Supports seed R ∧ stable R s := by
  constructor
  · rintro ⟨L,P,sc,inc,yes,no⟩
    exact ⟨⟨L,P,sc,inc⟩,paired sc sym yes no⟩
  · rintro ⟨supported,same⟩
    obtain ⟨sr,a,inc⟩ := (range_criterion seed sym).mp supported
    exact (extension_iff seed H s sym).mpr
      ⟨same,sr,a,inc,fun w v edge _ => inc H inSeed w v edge⟩

-- The earlier two-world model admits a selective guard and its negation.
-- Masking by the former alone leaves the changing existential untouched.
def outsider : Property Bool Bool := fun x _ => x = false

theorem one_side :
    Postulates D everywhere Tests.allR (pointed A) ∧ B Tests.allR ∧
    D Q ∧ D outsider ∧ D (neg outsider) ∧ D (mask outsider (ex Q)) ∧
    ¬ D (mask (neg outsider) (ex Q)) ∧ ex Q true ∧ ¬ ex Q false := by
  have sym : B Tests.allR := fun _ _ _ => True.intro
  have ok : D outsider := fun _ _ _ => Iff.rfl
  have side : D (mask outsider (ex Q)) := by
    intro w v _
    simp [mask,outsider,A]
  exact ⟨restricted,sym,allowed,ok,restricted.complements _ ok,side,
    fun other => changes.2 ((paired restricted sym side other true false True.intro).mp changes.1),
    changes⟩

-- Even changing the range and positivity cannot retain this fact and its
-- split under any guard on the same frame.
theorem no_split (H : Property Bool Bool) :
    ¬ ∃ (L : Domain Bool Bool) (P : Positive Bool Bool),
      Postulates L everywhere Tests.allR P ∧
      L (mask H (ex Q)) ∧ L (mask (neg H) (ex Q)) := by
  rintro ⟨_,_,sc,yes,no⟩
  have sym : B Tests.allR := fun _ _ _ => True.intro
  exact changes.2 ((paired sc sym yes no true false True.intro).mp changes.1)

-- A positive separation. Within each island all worlds communicate.
-- Only individual-independent predicates are also required to agree
-- between islands. Admissibility need not be closed under disjunction.
namespace Islands
abbrev World := Bool × Bool
def link : Access World := fun w v => w.1 = v.1
def pick : World → Bool := fun _ => true
def fact : Sentence World := fun w => w.1 = true
def guard : Property World Bool :=
  fun x w => if w.1 then x = false else w.2 = true

def lang : Domain World Bool := fun p =>
  Along link pick p ∧ ((∀ x w, p x w ↔ p (pick w) w) →
    ∀ w v, p (pick w) w ↔ p (pick v) v)

theorem holds {p : Property World Bool} (hp : ∀ w, p (pick w) w) : lang p :=
  ⟨fun w v _ => iff_of_true (hp w) (hp v),fun _ w v => iff_of_true (hp w) (hp v)⟩

theorem example_model : Postulates lang everywhere link (pointed pick) := by
  apply realize (R := link) (H := lang) pick (fun w => ⟨w,rfl⟩) (fun _ h => h.1)
  · intro p hp
    refine ⟨fun w v e => not_congr (hp.1 w v e),?_⟩
    intro uniform w v
    have same : ∀ x w, p x w ↔ p (pick w) w := by
      intro x u
      have equiv := not_congr (uniform x u)
      simp [neg, Logic.Scott.neg] at equiv
      exact equiv
    exact not_congr (hp.2 same w v)
  · exact holds (fun _ _ _ h => h)
  · exact holds (fun w _ hp ess v e => ⟨pick v,True.intro,(hp.1 w v e).mp ess.1⟩)

theorem separated :
    B link ∧ lang (mask guard fact) ∧ lang (mask (neg guard) fact) ∧
    ¬ lang guard ∧ ¬ lang (fun _ => fact) ∧
    fact (true,false) ∧ ¬ fact (false,true) := by
  have same : stable link fact :=
    fun _ _ e => ⟨fun h => e.symm.trans h, fun h => e.trans h⟩
  have both := (row_iff link pick guard fact).mpr
    ⟨same,fun w v e hw => by
      have hv := (same w v e).mp hw
      unfold fact at hw hv
      simp [guard,hw,hv,pick]⟩
  refine ⟨fun _ _ e => Eq.symm e,⟨both.1,?_⟩,⟨both.2,?_⟩,?_,?_,rfl,by simp [fact]⟩
  · intro unif
    have bad := unif false (true,false)
    simp [mask,guard,fact,pick] at bad
  · intro unif
    have bad := unif false (true,false)
    simp [mask, neg, Logic.Scott.neg, guard, fact, pick] at bad
  · intro h
    have bad := h.1 (false,true) (false,false) rfl
    simp [guard] at bad
  · intro h
    have bad := h.2 (fun _ _ => Iff.rfl) (true,false) (false,true)
    simp [fact] at bad

end Islands
end Guards

end Philosophy.Arguments.Ontological
