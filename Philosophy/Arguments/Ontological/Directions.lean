module

public import Philosophy.Arguments.Ontological.Coverage

@[expose] public section
namespace Philosophy.Arguments.Ontological

/- The source inference uses a possibility at every world and a persistent
   consequent. What if we remove symmetry and allow varying populations? -/
namespace Directions
open ScottKB ScottKB.Varying ScottKB.Admissible ScottKB.Frames Guards
variable {W I J : Type} {R : Access W} {L : Domain W I} {P : Positive W I}
  {E : Property W I} {T : Sentence W}

def occupied (D : Domain W I) (e : Property W I) (p : Positive W I) :=
  exAt e (god D p)

structure Region (r : Access W) (t : Sentence W) : Prop where
  near : ∀ w, ∃ v, r w v ∧ t v
  closed : ∀ w, t w → ∀ v, r w v → t v

theorem region (sc : Postulates L E R P) : Region R (occupied L E P) :=
  ⟨fun w => possible sc sc.godAllowed (sc.a3 w), persist sc⟩

/- A world with a bearer represents itself. A missing world uses a reachable
   representative just once. No symmetry, seriality or inhabitance assumed. -/
structure Survey (r : Access W) (e : Property W I) (t : Sentence W) where
  region : Region r t
  atWorld : W → W
  who : W → I
  lands : ∀ w, t (atWorld w)
  localAt : ∀ w, t w → atWorld w = w
  access : ∀ w, atWorld w = w ∨ r w (atWorld w)
  present : ∀ w, e (who w) (atWorld w)

namespace Survey
variable (d : Survey R E T)

def val : Positive W I := fun p w => p (d.who w) (d.atWorld w)
def admitted : Domain W I :=
  fun p => ∀ w v, R w v → (d.val p w ↔ d.val p v)

theorem here (p : Property W I) (ok : d.admitted p) (w : W) :
    d.val p w ↔ d.val p (d.atWorld w) := by
  rcases d.access w with h|h
  · rw [h]
  · exact ok w _ h

theorem in_place (p : Property W I) (w : W) (hw : T w) :
    d.val p w ↔ p (d.who w) w := by
  unfold val
  rw [d.localAt w hw]

theorem exemplar (w : W) : god d.admitted d.val (d.who w) (d.atWorld w) :=
  fun p ok h => (d.here p ok w).mpr h

theorem necessity (w : W) :
    nec d.admitted E R (d.who w) (d.atWorld w) := by
  intro p ok ess v e
  have live := d.region.closed _ (d.lands w) v e
  have pos := (d.here p ok w).mp ess.1
  exact ⟨d.who v,(d.in_place E v live).mp (d.present v),
    (d.in_place p v live).mp ((ok _ _ e).mp pos)⟩

theorem build : Postulates d.admitted E R d.val := by
  refine ⟨fun p hp w v e => not_congr (hp w v e),
    fun w v _ => iff_of_true (d.exemplar w) (d.exemplar v),
    fun w v _ => iff_of_true (d.necessity w) (d.necessity v),
    fun _ _ _ h => h,fun _ _ _ h => h,?_,d.exemplar,
    fun _ hp w h v e => (hp w v e).mp h,d.necessity⟩
  intro p q hp hq w pos imp
  obtain ⟨v,e,live⟩ := d.region.near w
  exact (hq w v e).mpr ((d.in_place q v live).mpr
    (imp v e (d.who v) ((d.in_place E v live).mp (d.present v))
      ((d.in_place p v live).mp ((hp w v e).mp pos))))

theorem exact_set (w : W) : occupied d.admitted E d.val w ↔ T w := by
  constructor
  · rintro ⟨x,_,g⟩
    exact g (fun _ => T) (fun u v _ => iff_of_true (d.lands u) (d.lands v)) (d.lands w)
  · intro live
    exact ⟨d.who w,(d.in_place E w live).mp (d.present w),
      (d.in_place (god d.admitted d.val) w live).mp (d.exemplar w)⟩
end Survey

theorem constant_sign (sc : Postulates L E R P) (p : Property W I) (hp : L p)
    (w v : W) (e : R w v) : P p w ↔ P p v := by
  refine ⟨fun h => sc.a4 p hp w h v e,fun h => Classical.byContradiction (fun n => ?_)⟩
  exact sc.a1a p hp v (sc.a4 (neg p) (sc.complements p hp) w (sc.a1b p hp w n) v e) h

theorem extract (sc : Postulates L E R P) :
    ∃ d : Survey R E (occupied L E P), ∀ p, L p → d.admitted p := by
  have rep : ∀ w, ∃ v, occupied L E P v ∧
      (occupied L E P w → v = w) ∧ (v = w ∨ R w v) := by
    intro w
    by_cases hw : occupied L E P w
    · exact ⟨w,hw,fun _ => rfl,.inl rfl⟩
    obtain ⟨v,e,ok⟩ := (region sc).near w
    exact ⟨v,ok,fun h => (hw h).elim,.inr e⟩
  let f w := Classical.choose (rep w)
  have spec w := Classical.choose_spec (rep w)
  have g : ∀ w, ∃ x, E x (f w) ∧ god L P x (f w) := fun w => (spec w).1
  let d : Survey R E (occupied L E P) :=
    ⟨region sc,f,fun w => Classical.choose (g w),fun w => (spec w).1,
    fun w => (spec w).2.1,fun w => (spec w).2.2,fun w => (Classical.choose_spec (g w)).1⟩
  refine ⟨d,?_⟩
  intro p ok
  have readAt : ∀ w, P p w ↔ d.val p w := by
    intro w
    have gw : god L P (d.who w) (d.atWorld w) := (Classical.choose_spec (g w)).2
    have same : P p w ↔ P p (d.atWorld w) := by
      rcases d.access w with eq|e
      · rw [eq]
      · exact constant_sign sc p ok w _ e
    refine same.trans ⟨gw p ok,fun h => Classical.byContradiction (fun hn => ?_)⟩
    exact gw (neg p) (sc.complements p ok) (sc.a1b p ok _ hn) h
  exact fun w v e => (readAt w).symm.trans ((constant_sign sc p ok w v e).trans (readAt v))

def Extends (r : Access W) (e : Property W I) (seed : Domain W I) :=
  ∃ (d : Domain W I) (p : Positive W I), Postulates d e r p ∧ ∀ q, seed q → d q

theorem criterion (seed : Domain W I) :
    Extends R E seed ↔ ∃ (t : Sentence W) (d : Survey R E t), ∀ p, seed p → d.admitted p := by
  constructor
  · rintro ⟨_,_,sc,inc⟩
    obtain ⟨d,h⟩ := extract sc
    exact ⟨_,d,fun p hp => h p (inc p hp)⟩
  · rintro ⟨_,d,h⟩
    exact ⟨_,_,d.build,h⟩
end Directions

namespace Directions
open ScottKB ScottKB.Varying ScottKB.Admissible ScottKB.Frames Guards
variable {W I J : Type} {R : Access W} {L : Domain W I} {P : Positive W I}
  {E : Property W I} {T : Sentence W}

theorem realize_region (ok : Region R T) (pop : ∀ w, T w → ∃ x, E x w) :
    ∃ (d : Domain W I) (p : Positive W I),
      Postulates d E R p ∧ ∀ w, occupied d E p w ↔ T w := by
  have rep : ∀ w, ∃ v, T v ∧ (T w → v = w) ∧ (v = w ∨ R w v) := by
    intro w
    by_cases hw : T w
    · exact ⟨w,hw,fun _ => rfl,.inl rfl⟩
    obtain ⟨v,e,alive⟩ := ok.near w
    exact ⟨v,alive,fun h => (hw h).elim,.inr e⟩
  let f w := Classical.choose (rep w)
  have spec w := Classical.choose_spec (rep w)
  have existsI w := pop (f w) (spec w).1
  let d : Survey R E T :=
    ⟨ok,f,fun w => Classical.choose (existsI w),fun w => (spec w).1,
    fun w => (spec w).2.1,fun w => (spec w).2.2,fun w => Classical.choose_spec (existsI w)⟩
  exact ⟨_,_,d.build,d.exact_set⟩

theorem region_iff (r : Access W) (e : Property W I) (t : Sentence W) :
    (∃ (d : Domain W I) (p : Positive W I),
      Postulates d e r p ∧ ∀ w, occupied d e p w ↔ t w) ↔
    Region r t ∧ ∀ w, t w → ∃ x, e x w := by
  constructor
  · rintro ⟨d,p,sc,same⟩
    have re := region sc
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro w
      obtain ⟨v,h,yes⟩ := re.near w
      exact ⟨v,h,(same v).mp yes⟩
    · exact fun w hw v edge => (same v).mp (re.closed w ((same w).mpr hw) v edge)
    · intro w yes
      obtain ⟨x,ex,_⟩ := (same w).mpr yes
      exact ⟨x,ex⟩
  · exact fun h => realize_region h.1 h.2

/-- The starting point for the possibility need not be the destination w. -/
def feeds (r : Access W) (w : W) :=
  ∃ x, ∀ y, r x y → Reach r y w

theorem reaches_occupied (sc : Postulates L E R P) {w : W} (hit : feeds R w) :
    occupied L E P w := by
  obtain ⟨x,all⟩ := hit
  obtain ⟨y,e,yes⟩ := (region sc).near x
  exact along_path _ (region sc).closed yes (all y e)

theorem complement (r : Access W) (w : W) (h : ¬feeds r w) :
    Region r (fun y => ¬ Reach r y w) := by
  constructor
  · intro x
    apply Classical.byContradiction
    intro none
    exact h ⟨x,fun y edge => Classical.byContradiction fun miss => none ⟨y,edge,miss⟩⟩
  · intro y n z e path
    apply n
    clear n h
    induction path with
    | refl => exact .step .refl e
    | step _ uv ih => exact .step ih uv

def forcedAt (r : Access W) (e : Property W I) (w : W) :=
  ∀ (d : Domain W I) (p : Positive W I), Postulates d e r p → occupied d e p w

theorem must_iff (r : Access W) (pop : ∀ w, ∃ x, E x w) (w : W) :
    forcedAt r E w ↔ feeds r w := by
  constructor
  · intro forced
    apply Classical.byContradiction
    intro missed
    obtain ⟨d,p,sc,same⟩ := realize_region (complement r w missed) (fun v _ => pop v)
    exact (same w).mp (forced d p sc) .refl
  · exact fun yes _ _ sc => reaches_occupied sc yes

theorem boxed_iff (r : Access W) (pop : ∀ w, ∃ x, E x w) :
    (∀ (d : Domain W I) (p : Positive W I), Postulates d E r p →
       valid (box r (occupied d E p))) ↔
    ∀ w v, r w v → feeds r v := by
  constructor
  · exact fun boxall w v e => (must_iff r pop v).mp fun d p sc => boxall d p sc w v e
  · exact fun reach _ _ sc w v e => reaches_occupied sc (reach w v e)

theorem finite_return {w : W} (back : ∀ v, R w v → Reach R v w) : feeds R w := ⟨w,back⟩

theorem same_successors (linked : connectedSuccessors R) {w v : W} (e : R w v) :
    feeds R v := ⟨w,fun y wy => linked w y v wy e⟩

/-- The earlier conclusion using B is recovered on the same varying domains. -/
theorem recover (sc : Postulates L E R P) (sym : B R) : valid (occupied L E P) ∧
    valid (box R (occupied L E P)) := by
  have act : valid (occupied L E P) :=
    fun w => reaches_occupied sc (finite_return fun v e => .step .refl (sym w v e))
  exact ⟨act,fun _ v _ => act v⟩
end Directions

namespace Directions
open ScottKB ScottKB.Varying ScottKB.Admissible ScottKB.Frames Guards
variable {W I J : Type} {R : Access W} {E : Property W I} {T : Sentence W}

def Enough (d : Survey R E T) (H : J → Property W I) :=
  (∀ w, T w) ∧ ∀ w v, R w v → w ≠ v → ∃ j, H j (d.who w) w

theorem guards (d : Survey R E T) (H : J → Property W I)
    (kept : ∀ j, d.admitted (H j)) :
    (∀ s, (∀ j, d.admitted (mask (H j) s)) → stable R s) ↔ Enough d H := by
  have atAll : (∀ s, (∀ j, d.admitted (mask (H j) s)) → stable R s) → ∀ w, T w := by
    intro test w
    apply Classical.byContradiction
    intro missing
    have hidden : ∀ j, d.admitted (mask (H j) (fun u => w = u)) := by
      intro j u v _
      exact iff_of_false (fun h => missing (h.2.symm ▸ d.lands u))
        (fun h => missing (h.2.symm ▸ d.lands v))
    obtain ⟨y,e,inside⟩ := d.region.near w
    have eq := (test _ hidden w y e).mp rfl
    exact missing (eq.symm ▸ inside)
  have bridge (all : ∀ w, T w) (p : Property W I) :
      d.admitted p ↔ PropertyRanges.Along R d.who p := by
    have same := fun w => d.in_place p w (all w)
    exact ⟨fun adm w v e => (same w).symm.trans ((adm w v e).trans (same v)),
      fun adm w v e => (same w).trans ((adm w v e).trans (same v).symm)⟩
  constructor
  · intro test
    have all := atAll test
    exact ⟨all,(Coverage.coverage R d.who H (fun j => (bridge all _).mp (kept j))).mp
      (fun s both => test s (fun j => (bridge all _).mpr (both j)))⟩
  · rintro ⟨all,cover⟩ s tested
    exact (Coverage.coverage R d.who H (fun j => (bridge all _).mp (kept j))).mpr
      cover s (fun j => (bridge all _).mp (tested j))

def addTests (seed : Domain W I) (H : J → Property W I) (s : Sentence W) :
    Domain W I := fun p => seed p ∨ ∃ j, p = mask (H j) s

theorem every_extension (seed : Domain W I) (H : J → Property W I)
    (kept : ∀ j, seed (H j)) :
    (∀ s, Extends R E (addTests seed H s) → stable R s) ↔
    ∀ (t : Sentence W) (d : Survey R E t), (∀ p, seed p → d.admitted p) → Enough d H := by
  constructor
  · intro force t d admits
    apply (guards d H (fun j => admits _ (kept j))).mp
    intro s tested
    apply force s
    refine (criterion _).mpr ⟨t,d,?_⟩
    rintro p (h|⟨j,rfl⟩)
    · exact admits p h
    · exact tested j
  · intro all s ext
    obtain ⟨t,d,inc⟩ := (criterion _).mp ext
    have admits : ∀ p, seed p → d.admitted p := fun p hp => inc p (.inl hp)
    exact (guards d H (fun j => admits _ (kept j))).mpr (all t d admits) s
      (fun j => inc _ (.inr ⟨j,rfl⟩))

/- In this directed example everyone exists and *all* properties qualify.
   The second world has an exemplar. The first does not. -/
namespace Controls
def loop (keep : Bool) : Access Bool := fun w v => v = true ∨ (keep = true ∧ w = false)
def resident : Sentence Bool := fun w => w = true
def test (b : Bool) : Survey (loop b) (everywhere (I := Unit)) resident where
  region := ⟨fun _ => ⟨true,.inl rfl,rfl⟩,fun _ h _ e =>
    e.elim id fun a => (Bool.noConfusion (h.symm.trans a.2))⟩
  atWorld := fun _ => true
  who := fun _ => ()
  lands := fun _ => rfl
  localAt := fun _ h => h.symm
  access := fun _ => Or.inr (.inl rfl)
  present := fun _ => True.intro

theorem no_empty_population (b : Bool) :
    Postulates full everywhere (loop b) (test b).val ∧
    (∀ w, occupied full everywhere (test b).val w ↔ w = true) := by
  have both : (test b).admitted = full := by
    funext p
    exact propext ⟨fun _ => True.intro,fun _ _ _ _ => Iff.rfl⟩
  rw [← both]
  exact ⟨(test b).build,(test b).exact_set⟩

theorem toggle (b : Bool) :
    ¬occupied full everywhere (test b).val false ∧
    (valid (box (loop b) (occupied full everywhere (test b).val)) ↔ b = false) ∧
    ¬ stable (loop b) resident := by
  have spec := (no_empty_population b).2
  refine ⟨fun h => Bool.noConfusion ((spec _).mp h),⟨?_,?_⟩,
          fun agree => Bool.noConfusion ((agree false true (.inl rfl)).mpr rfl)⟩
  · intro yes
    cases b with
    | false => rfl
    | true => exact Bool.noConfusion ((spec _).mp (yes false false (.inr ⟨rfl,rfl⟩)))
  · rintro rfl w v (e|⟨bad,_⟩)
    · exact (spec v).mpr e
    · exact Bool.noConfusion bad

-- All three worlds forced, although one outgoing edge never returns.
open Tests
def fork : Access Three := fun u v =>
  (u = .a ∧ v = .b) ∨ (u = .b ∧ (v = .a ∨ v = .c)) ∨ (u = .c ∧ v = .c)

theorem feed_all : ∀ w, feeds fork w := by
  intro w
  cases w with
  | a =>
    refine ⟨.a,?_⟩
    rintro y (⟨_,rfl⟩|⟨bad,_⟩|⟨bad,_⟩)
    · exact .step .refl (.inr (.inl ⟨rfl,.inl rfl⟩))
    · cases bad
    · cases bad
  | b =>
    refine ⟨.a,?_⟩
    rintro y (⟨_,rfl⟩|⟨bad,_⟩|⟨bad,_⟩)
    · exact .refl
    · cases bad
    · cases bad
  | c =>
    refine ⟨.c,?_⟩
    rintro y (⟨bad,_⟩|⟨bad,_⟩|⟨_,rfl⟩)
    · cases bad
    · cases bad
    · exact .refl

theorem no_return : fork .b .c ∧ ¬ Reach fork .c .b ∧ ¬ connectedSuccessors fork := by
  have stays : ∀ w, Reach fork .c w → w = .c := by
    intro w path
    induction path with
    | refl => rfl
    | step _ edge ih =>
      rw [ih] at edge
      rcases edge with ⟨bad,_⟩|⟨bad,_⟩|⟨_,h⟩
      · cases bad
      · cases bad
      · exact h
  have e : fork .b .c := .inr (.inl ⟨rfl,.inr rfl⟩)
  refine ⟨e,?_,?_⟩
  · intro h
    cases stays _ h
  · intro h
    cases stays _ (h .b .c .a e (.inr (.inl ⟨rfl,.inl rfl⟩)))

theorem attainable : ∃ (d : Domain Three Unit) (p : Positive Three Unit),
    Postulates d everywhere fork p ∧ valid (occupied d everywhere p) := by
  have serial : Region fork (fun _ => True) := by
    refine ⟨?_,fun _ _ _ _ => True.intro⟩
    intro w
    cases w with
    | a => exact ⟨.b,.inl ⟨rfl,rfl⟩,True.intro⟩
    | b => exact ⟨.a,.inr (.inl ⟨rfl,.inl rfl⟩),True.intro⟩
    | c => exact ⟨.c,.inr (.inr ⟨rfl,rfl⟩),True.intro⟩
  obtain ⟨d,p,sc,same⟩ := realize_region (E := everywhere (I := Unit)) serial
    (fun _ _ => ⟨(),True.intro⟩)
  exact ⟨d,p,sc,fun w => (same w).mpr True.intro⟩
end Controls
end Directions

end Philosophy.Arguments.Ontological
