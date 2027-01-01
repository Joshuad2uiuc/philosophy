module

public import Philosophy.Arguments.Ontological.Distinguishability

@[expose] public section
namespace Philosophy.Arguments.Ontological

/- Three ways to reach the same conclusion. The cost of the second route
   is closure of the admitted range under pointed descriptions. -/
namespace Paths
open ScottKB ScottKB.Admissible ScottKB.Varying PropertyRanges Anonymity
variable {W I : Type} {R : Access W} {P : Positive W I} {H : Domain W I}

def occupiedAt (d : Domain W I) (p : Positive W I) := exAt everywhere (god d p)

/-- Keep only the primitive assumptions used by the reduced proof,
    relativized to a property range. Include the formation rules separately. -/
structure Few (h : Domain W I) (r : Access W) (p : Positive W I) : Prop where
  form : h (god h p)
  opp : h (neg (god h p))
  exactNE : h (nec h everywhere r)
  consistent : ∀ a, h a → ∀ w, p (neg a) w → ¬ p a w
  upward : ∀ a b, h a → h b → ∀ w, p a w → entailsAt everywhere r a b w → p b w
  divine : valid (p (god h p))
  existsPos : valid (p (nec h everywhere r))

def descriptive (h : Domain W I) (p : Positive W I) :=
  ∀ x w, god h p x w → h (description h x w)

theorem first (s : Postulates H everywhere R P) (b : B R) :
    valid (box R (occupiedAt H P)) := necessary s b

theorem possibly (s : Few H R P) (w : W) :
    dia R (occupiedAt H P) w := by
  apply Classical.byContradiction
  intro missing
  apply s.consistent _ s.form w _ (s.divine w)
  apply s.upward _ _ s.form s.opp w (s.divine w)
  intro v e y a g _
  exact missing ⟨v,e,y,a,g⟩

theorem carry (s : Few H R P) (d : descriptive H P) {w v : W}
    (e : R w v) (h : occupiedAt H P w) : occupiedAt H P v := by
  obtain ⟨x,_,gx⟩ := h
  have ne := gx _ s.exactNE (s.existsPos w)
  obtain ⟨y,live,desc⟩ := ne _ (d x w gx) (desc_essence H x w R) v e
  exact ⟨y,live,desc _ ⟨s.form,gx⟩⟩

theorem second (s : Few H R P) (d : descriptive H P) (b : B R) :
    valid (box R (occupiedAt H P)) := by
  intro _ v _
  obtain ⟨u,e,found⟩ := possibly s v
  exact carry s d (b v u e) found

theorem intersections (s : Few H R P) (h : meets H) (b : B R) :
    valid (box R (occupiedAt H P)) :=
  second s (fun x w _ => h (fun q => H q ∧ q x w) fun _ a => a.1) b

theorem third (poss : valid (dia R (occupiedAt H P))) (recur : ∀ w, ex (god H P) w → box R (ex (god H P)) w)
    (b : B R) : valid (box R (occupiedAt H P)) := by
  intro _ v _
  obtain ⟨u,e,x,_,hx⟩ := poss v
  obtain ⟨y,hy⟩ := recur u ⟨x,hx⟩ v (b v u e)
  exact ⟨y,True.intro,hy⟩

theorem price_of_third (s : Few H R P) (b : B R) :
    valid (box R (occupiedAt H P)) ↔ ∀ w, ex (god H P) w → box R (ex (god H P)) w := by
  constructor
  · intro goal w _ v edge
    obtain ⟨x,_,g⟩ := goal w v edge
    exact ⟨x,g⟩
  · exact fun r => third (possibly s) r b

theorem weaken (s : Postulates H everywhere R P) : Few H R P :=
  ⟨s.godAllowed,s.complements _ s.godAllowed,s.necAllowed,s.a1a,s.a2,s.a3,s.a5⟩

theorem live_noncollapsed :
    Few symmetric Tests.allR (pointed id) ∧
    descriptive symmetric (pointed id) ∧
    valid (box Tests.allR (occupiedAt symmetric (pointed id))) ∧
    ¬ Collapse Tests.allR :=
  ⟨weaken flip_model,fun x w _ => flip_meets (fun q => symmetric q ∧ q x w) fun _ a => a.1,
    intersections (weaken flip_model) flip_meets sym_all,Distinguishability.no_external⟩

/- Negative control. Keep the axes separately and omit their intersections.
    A1b fails. Even A4 holds in this model. -/
namespace Axes
def range : Domain Bool Bool := fun p =>
  (∀ x w v, p x w ↔ p x v) ∨ (∀ x y w, p x w ↔ p y w)
def positive : Positive Bool Bool := fun p _ => ∀ x, p x true
def world : Property Bool Bool := fun _ w => w = true
theorem here (x w : Bool) : god range positive x w ↔ w = true := by
  constructor
  · exact fun gx => gx world (.inr fun _ _ _ => Iff.rfl) (fun _ => rfl)
  · rintro rfl _ _ h
    exact h x

theorem empty_essences (x w : Bool) (p : Property Bool Bool) (ok : range p) :
    ¬essence range everywhere Tests.allR p x w := by
  rintro ⟨h,use⟩
  rcases ok with a|a
  · have nope : (!w) = w :=
      use (fun _ v => v = w) (.inr fun _ _ _ => Iff.rfl) rfl (!w) True.intro x
        True.intro ((a x w _).mp h)
    cases w <;> contradiction
  · have nope : (!x) = x :=
      use (fun y _ => y = x) (.inl fun _ _ _ => Iff.rfl) rfl w True.intro (!x)
        True.intro ((a x _ w).mp h)
    cases x <;> contradiction

theorem all_nec (x w : Bool) : nec range everywhere Tests.allR x w :=
  fun p ok e => False.elim (empty_essences x w p ok e)

theorem thin : Few range Tests.allR positive := by
  have g : range (god range positive) :=
    .inr fun x y w => (here x w).trans (here y w).symm
  refine ⟨g,.inr (fun x y w => not_congr ((here x w).trans (here y w).symm)),
    .inl (fun x u v => iff_of_true (all_nec x u) (all_nec x v)),?_,?_,?_,?_⟩
  · exact fun _ _ _ n a => n true (a true)
  · exact fun _ _ _ _ _ a imp x => imp true True.intro _ True.intro (a x)
  · exact fun _ x => (here x true).mpr rfl
  · exact fun _ x => all_nec x true

theorem misses : ¬ valid (box Tests.allR (occupiedAt range positive)) := by
  intro h
  obtain ⟨x,_,g⟩ := h true false True.intro
  exact Bool.noConfusion ((here x false).mp g)

theorem need_formation :
    Few range Tests.allR positive ∧ A4 Tests.allR positive ∧
    ¬ A1b positive ∧ ¬ descriptive range positive ∧
    ¬ valid (box Tests.allR (occupiedAt range positive)) := by
  refine ⟨thin,fun _ _ h _ _ => h,?_,fun d => misses (second thin d sym_all),misses⟩
  intro b
  have h := b (fun x _ => x = true) true (fun a => Bool.noConfusion (a false))
  exact h true rfl
end Axes
end Paths

end Philosophy.Arguments.Ontological
