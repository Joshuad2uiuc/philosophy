module

public import Philosophy.Arguments.Ontological.Directions

@[expose] public section
namespace Philosophy.Arguments.Ontological

namespace Populations
open ScottKB ScottKB.Varying ScottKB.Frames ScottKB.Admissible Directions
variable {W I : Type} {R : Access W} {L : Domain W I} {P : Positive W I} {E : Property W I}

def viable (r : Access W) (e : Property W I) (w : W) :=
  ∀ z, Reach r w z → ∃ x, e x z

def viableFeed (r : Access W) (e : Property W I) (w : W) :=
  ∃ x, ∀ y, r x y → viable r e y → Reach r y w

theorem onward {u v z : W} (e : R u v) (path : Reach R v z) : Reach R u z := by
  induction path with
  | refl => exact .step .refl e
  | step _ edge ih => exact .step ih edge

theorem can_host (sc : Postulates L E R P) (w : W) (occ : occupied L E P w) :
    viable R E w := by
  intro z path
  obtain ⟨x,ex,_⟩ := along_path _ (region sc).closed occ path
  exact ⟨x,ex⟩

def live (r : Access W) (e : Property W I) := ∀ w, ∃ y, r w y ∧ viable r e y

theorem frontier (ok : live R E) : Region R (viable R E) :=
  ⟨ok,fun _ a _ e z path => a z (onward e path)⟩

theorem inhabited_range (r : Access W) (e : Property W I) :
    (∃ (d : Domain W I) (p : Positive W I), Postulates d e r p) ↔ live r e := by
  constructor
  · rintro ⟨_,_,sc⟩ w
    obtain ⟨y,edge,h⟩ := (region sc).near w
    exact ⟨y,edge,can_host sc y h⟩
  · intro ok
    obtain ⟨d,p,sc,_⟩ := realize_region (frontier ok) (fun w h => h w .refl)
    exact ⟨d,p,sc⟩

theorem might (r : Access W) (e : Property W I) (w : W) :
    (∃ (d : Domain W I) (p : Positive W I), Postulates d e r p ∧ occupied d e p w) ↔
    live r e ∧ viable r e w := by
  constructor
  · rintro ⟨d,p,sc,h⟩
    exact ⟨(inhabited_range _ _).mp ⟨d,p,sc⟩,can_host sc w h⟩
  · rintro ⟨ok,h⟩
    obtain ⟨d,p,sc,same⟩ := realize_region (frontier ok) (fun v a => a v .refl)
    exact ⟨d,p,sc,(same w).mpr h⟩

/-- If the surrounding assumptions are impossible the left side is vacuous.
    This happens on the right too, so inspect inhabited_range separately. -/
theorem must (r : Access W) (e : Property W I) (w : W) :
    forcedAt r e w ↔ viableFeed r e w := by
  constructor
  · intro force
    apply Classical.byContradiction
    intro fail
    let t := fun y => viable r e y ∧ ¬Reach r y w
    have active : Region r t := by
      constructor
      · intro x
        apply Classical.byContradiction
        intro none
        exact fail ⟨x,fun y edge good =>
          Classical.byContradiction fun no => none ⟨y,edge,good,no⟩⟩
      · intro x hx y h
        exact ⟨fun z path => hx.1 _ (onward h path),fun path => hx.2 (onward h path)⟩
    obtain ⟨d,p,sc,same⟩ := realize_region active (fun v h => h.1 v .refl)
    exact ((same w).mp (force d p sc)).2 .refl
  · rintro ⟨x,h⟩ d p sc
    obtain ⟨v,edge,a⟩ := (region sc).near x
    exact along_path _ (region sc).closed a (h v edge (can_host sc _ a))

theorem boxed (r : Access W) (e : Property W I) :
    (∀ (d : Domain W I) (p : Positive W I), Postulates d e r p →
       valid (box r (occupied d e p))) ↔
    ∀ w v, r w v → viableFeed r e v := by
  constructor
  · exact fun h w v edge => (must _ _ _).mp fun d p sc => h d p sc w v edge
  · exact fun h d p sc w v edge => (must _ _ _).mpr (h w v edge) d p sc

theorem earlier (r : Access W) (pop : ∀ w, ∃ x, E x w) (w : W) :
    viableFeed r E w ↔ feeds r w := (must _ _ _).symm.trans (must_iff r pop w)

/- The origin sees two intermediate worlds. Both lead to the terminal
world. Removing the population on one branch forces the other branch
to host a bearer, while the postulates still have a model. -/
inductive Place where | origin | left | right | endpt
open Place

def split : Access Place
  | origin,y => y = left ∨ y = right
  | _,y => y = endpt
def oneEmpty : Property Place Unit := fun _ w => w ≠ right

theorem intermediate :
    live split oneEmpty ∧ forcedAt split oneEmpty left ∧
    ¬forcedAt split (everywhere (I := Unit)) left ∧
    ¬(∀ (d : Domain Place Unit) (p : Positive Place Unit), Postulates d oneEmpty split p →
          valid (box split (occupied d oneEmpty p))) := by
  have sink : ∀ z, Reach split endpt z → z = endpt := by
    intro z path
    induction path with
    | refl => rfl
    | step _ e ih => rw [ih] at e; exact e
  have stays (s : Place) (h : s = left ∨ s = right) :
      ∀ z, Reach split s z → z = s ∨ z = endpt := by
    intro z path
    induction path with
    | refl => exact .inl rfl
    | step _ edge ih =>
      right
      rcases ih with eq|eq
      · rw [eq] at edge
        rcases h with rfl|rfl <;> exact edge
      · rw [eq] at edge
        exact edge
  have liveE : live split oneEmpty := by
    have endok : viable split oneEmpty endpt :=
      fun z path => ⟨(),by rw [sink z path]; intro eq; cases eq⟩
    intro x
    cases x with
    | origin =>
      refine ⟨left,.inl rfl,fun z path => ⟨(),?_⟩⟩
      rcases stays left (.inl rfl) z path with rfl|rfl <;> intro eq <;> cases eq
    | _ => exact ⟨endpt,rfl,endok⟩
  refine ⟨liveE,(must _ _ _).mpr ⟨origin,?_⟩,?_,?_⟩
  · intro y edge good
    change y = left ∨ y = right at edge
    rcases edge with rfl|rfl
    · exact .refl
    · obtain ⟨_,no⟩ := good right .refl
      exact (no rfl).elim
  · intro all
    obtain ⟨x,h⟩ := (must_iff split (fun _ => ⟨(),True.intro⟩) left).mp all
    cases x with
    | origin =>
      rcases stays right (.inr rfl) left (h right (.inr rfl)) with bad|bad <;> cases bad
    | _ => cases sink left (h endpt rfl)
  · intro all
    obtain ⟨d,p,sc⟩ := (inhabited_range _ _).mpr liveE
    obtain ⟨_,bad,_⟩ := all d p sc origin right (.inr rfl)
    exact bad rfl

end Populations

namespace Populations
open ScottKB ScottKB.Varying ScottKB.Frames ScottKB.Admissible Directions
variable {W I : Type} {R : Access W} {L : Domain W I} {P : Positive W I} {E : Property W I}

/-- Require only enough available predicates to distinguish *worlds*.
    No ability to distinguish individuals in the same world is needed. -/
def discerns (d : Domain W I) := ∀ w v, w ≠ v →
  ∃ p, d p ∧ (∀ x, p x w) ∧ (∀ x, ¬p x v)

def terminal (r : Access W) (w : W) := ∀ v, r w v → v = w

theorem full_discerns : discerns (full (W := W) (I := I)) :=
  fun w _ ne => ⟨fun _ v => w = v,True.intro,fun _ => rfl,fun _ => ne⟩

theorem occupied_at (sc : Postulates L E R P) (sep : discerns L) (w : W) :
    occupied L E P w ↔ terminal R w := by
  constructor
  · intro h v edge
    have g := (region sc).closed w h v edge
    obtain ⟨d,adm⟩ := extract sc
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,ok,a,b⟩ := sep w v (Ne.symm ne)
    have step := adm p ok w v edge
    exact b _ ((d.in_place p v g).mp (step.mp ((d.in_place p w h).mpr (a _))))
  · intro endHere
    obtain ⟨v,edge,h⟩ := (region sc).near w
    exact endHere v edge ▸ h

theorem boxed_at (sc : Postulates L E R P) (sep : discerns L) (w : W) :
    box R (occupied L E P) w ↔ ∀ v, R w v → terminal R v :=
  ⟨fun h v e => (occupied_at sc sep v).mp (h v e),
   fun h v e => (occupied_at sc sep v).mpr (h v e)⟩

structure Centers (r : Access W) (e : Property W I) where
  point : W → W
  sees : ∀ w, r w (point w)
  agrees : ∀ w v, r w v → point w = point v
  stop : ∀ w, terminal r (point w)
  pop : ∀ w, ∃ x, e x (point w)

theorem center_of (sc : Postulates L E R P) (sep : discerns L) :
    Nonempty (Centers R E) := by
  obtain ⟨d,adm⟩ := extract sc
  have fixed : ∀ w v, R w v → d.atWorld w = d.atWorld v := by
    intro w v edge
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,ok,a,b⟩ := sep _ _ ne
    exact b _ ((adm p ok w v edge).mp (a _))
  have sees : ∀ w, R w (d.atWorld w) := by
    intro w
    obtain ⟨v,edge,h⟩ := (region sc).near w
    rw [fixed w v edge,d.localAt v h]
    exact edge
  exact ⟨d.atWorld,sees,fixed,fun w => (occupied_at sc sep _).mp (d.lands w),
    fun w => ⟨d.who w,d.present w⟩⟩

theorem realize_centers (c : Centers R E) : ∃ p, Postulates full E R p := by
  let terminalSet := terminal R
  have good : Region R terminalSet := by
    refine ⟨fun w => ⟨_,c.sees w,c.stop w⟩,?_⟩
    intro w h v edge
    exact (h v edge).symm ▸ h
  have chosen : ∀ w, terminal R w → ∃ x, E x w := by
    intro w h
    have p := c.pop w
    rw [h _ (c.sees w)] at p
    exact p
  let f (u : { w // terminal R w }) := Classical.choose (chosen u.val u.property)
  let g (w : W) := f ⟨c.point w,c.stop w⟩
  have fixed (w v : W) (e : R w v) : g w = g v :=
    congrArg f (Subtype.ext (c.agrees w v e))
  let d : Survey R E terminalSet :=
    ⟨good,c.point,g,c.stop,fun w h => h _ (c.sees w),fun w => .inr (c.sees w),
      fun w => Classical.choose_spec (chosen _ (c.stop w))⟩
  have all : d.admitted = full := by
    funext p
    apply propext
    refine ⟨fun _ => True.intro,?_⟩
    intro _ w v e
    change p (g w) (c.point w) ↔ p (g v) (c.point v)
    rw [fixed _ _ e,c.agrees _ _ e]
  exact ⟨d.val,all ▸ d.build⟩

theorem full_range (r : Access W) (e : Property W I) :
    (∃ p, Postulates full e r p) ↔ Nonempty (Centers r e) := by
  constructor
  · rintro ⟨_,sc⟩
    exact center_of sc full_discerns
  · rintro ⟨c⟩
    exact realize_centers c

theorem extension (r : Access W) (e : Property W I) :
    (∃ (d : Domain W I) (p : Positive W I), Postulates d e r p ∧ discerns d) ↔
      ∃ p, Postulates full e r p := by
  constructor
  · rintro ⟨_,_,sc,sep⟩
    exact (full_range r e).mpr (center_of sc sep)
  · rintro ⟨p,sc⟩
    exact ⟨full,p,sc,full_discerns⟩

theorem at_most_one (sc : Postulates L E R P) (sep : discerns L) :
    valid (box R (occupied L E P)) ↔ ∀ w u v, R w u → R w v → u = v := by
  obtain ⟨c⟩ := center_of sc sep
  constructor
  · intro all w u v a b
    have f := ((boxed_at sc sep w).mp (all w) u a) _ (c.sees u)
    have g := ((boxed_at sc sep w).mp (all w) v b) _ (c.sees v)
    exact f.symm.trans (((c.agrees w u a).symm.trans (c.agrees w v b)).trans g)
  · intro single w
    obtain ⟨v,edge,h⟩ := (region sc).near w
    intro u a
    exact single w v u edge a ▸ h

theorem return_to_symmetry (sc : Postulates L E R P) (sep : discerns L) :
    valid (occupied L E P) ↔ B R := by
  refine ⟨?_,fun h => (recover sc h).1⟩
  intro all w v e
  have eq := (occupied_at sc sep w).mp (all w) v e
  subst v
  exact e
end Populations

namespace Populations
open ScottKB ScottKB.Varying ScottKB.Frames ScottKB.Admissible Directions Directions.Controls ScottKB.Tests
variable {W I : Type} {R : Access W} {P : Positive W I} {E : Property W I}

/-- Restate the test with the vocabulary and nonempty population rule
    of the earlier unrestricted Scott reconstruction. -/
theorem original (pop : ∀ w, ∃ x, E x w) :
    (∃ p, Theory E R p) ↔ Nonempty (Centers R E) := by
  rw [← full_range]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,full_postulates.mpr ⟨h.a1a,h.a1b,h.a2,h.a3,h.a4,h.a5⟩⟩
  · rintro ⟨p,h⟩
    obtain ⟨a,b,c,d,e,f⟩ := full_postulates.mp h
    exact ⟨p,pop,a,b,c,d,e,f⟩

theorem original_tests (th : Theory E R P) :
    (valid (box R (exAt E (G P))) ↔ ∀ w u v, R w u → R w v → u = v) ∧
    (valid (exAt E (G P)) ↔ B R) := by
  have sc : Postulates full E R P :=
    full_postulates.mpr ⟨th.a1a,th.a1b,th.a2,th.a3,th.a4,th.a5⟩
  simpa only [occupied, full_god] using
    And.intro (at_most_one sc full_discerns) (return_to_symmetry sc full_discerns)

theorem revisit_fork :
    (∃ (d : Domain Three Unit) (p : Positive Three Unit),
       Postulates d everywhere fork p ∧ valid (occupied d everywhere p)) ∧
    ¬(∃ (d : Domain Three Unit) (p : Positive Three Unit),
       Postulates d everywhere fork p ∧ discerns d) := by
  refine ⟨attainable,?_⟩
  rintro ⟨d,p,sc,separates⟩
  have occ := reaches_occupied sc (feed_all .b)
  have eq := (occupied_at sc separates .b).mp occ .c no_return.1
  cases eq

theorem revisit_loop (b : Bool) :
    (∃ p, Theory (everywhere (I := Unit)) (loop b) p) ∧
    (∀ p, Theory (everywhere (I := Unit)) (loop b) p →
      (valid (box (loop b) (exAt everywhere (G p))) ↔ b = false) ∧
      ¬valid (exAt everywhere (G p))) := by
  obtain ⟨a,c,d,e,f,g⟩ := full_postulates.mp (no_empty_population b).1
  refine ⟨⟨_,fun _ => ⟨(),True.intro⟩,a,c,d,e,f,g⟩,?_⟩
  intro p h
  rw [(original_tests h).1,(original_tests h).2]
  constructor
  · cases b with
    | false =>
      refine ⟨fun _ => rfl,fun _ _ _ _ u v => ?_⟩
      have step : ∀ w x, loop false w x → x = true :=
        fun _ _ edge => edge.elim id (fun bad => Bool.noConfusion bad.1)
      exact (step _ _ u).trans (step _ _ v).symm
    | true =>
      exact ⟨fun single => (single false true false (.inl rfl) (.inr ⟨rfl,rfl⟩)),
        fun bad => Bool.noConfusion bad⟩
  · intro sym
    rcases sym false true (.inl rfl) with bad|⟨_,bad⟩ <;> cases bad
end Populations

end Philosophy.Arguments.Ontological
