module

public import Philosophy.Arguments.Ontological.PropertyRanges

@[expose] public section
namespace Philosophy.Arguments.Ontological

/- Remove symmetry and allow existence to vary. What force does A5 still have?
   All axioms are globally asserted, as are the persistence conditions. -/
namespace FrameConditions
open ScottKB ScottKB.Admissible ScottKB.Varying

variable {W I : Type} {R : Access W} {H : Domain W I}
  {E : Property W I} {P : Positive W I}

structure Background (d : Domain W I) (e : Property W I) (r : Access W)
    (pos : Positive W I) : Prop where
  complement : ∀ p, d p → d (neg p)
  admitG : d (god d pos)
  admitN : d (nec d e r)
  oneA : ∀ p, d p → ∀ w, pos (neg p) w → ¬ pos p w
  oneB : ∀ p, d p → ∀ w, ¬ pos p w → pos (neg p) w
  two : ∀ p q, d p → d q → ∀ w, pos p w → entailsAt e r p q w → pos q w
  three : valid (pos (god d pos))
  four : ∀ p, d p → ∀ w, pos p w → box r (pos p) w

def carries (r : Access W) (f : Sentence W) := ∀ w, f w → box r f w

theorem fifth_iff_carries (s : Background H E R P) :
    valid (P (nec H E R)) ↔ carries R (exAt E (god H P)) := by
  constructor
  · intro five
    exact persist ⟨s.complement,s.admitG,s.admitN,s.oneA,s.oneB,s.two,s.three,s.four,five⟩
  · intro move w
    apply s.two _ _ s.admitG s.admitN w (s.three w)
    intro v _ x live gx p hp ess u vu
    have pp : P p v := Classical.byContradiction fun hn =>
      gx _ (s.complement p hp) (s.oneB p hp v hn) ess.1
    obtain ⟨y,ey,gy⟩ := move v ⟨x,live,gx⟩ u vu
    exact ⟨y,ey,gy p hp (s.four p hp v pp u vu)⟩

theorem symmetric (s : Background H E R P) (sym : B R) :
    valid (P (nec H E R)) ↔ valid (box R (exAt E (god H P))) := by
  constructor
  · intro five
    exact necessary ⟨s.complement,s.admitG,s.admitN,s.oneA,s.oneB,s.two,s.three,s.four,five⟩ sym
  · exact fun goal => (fifth_iff_carries s).mpr fun w _ => goal w

-- Compare on one and the same non-symmetric reflexive transitive frame.
theorem directed_test :
    Background full everywhere Tests.directed Tests.anchor ∧
    valid (Tests.anchor (nec full everywhere Tests.directed)) ∧
    carries Tests.directed (exAt everywhere (god full Tests.anchor)) ∧
    ¬ valid (box Tests.directed (exAt everywhere (god full Tests.anchor))) := by
  obtain ⟨sc,_,_,_,miss,_⟩ := Tests.omit_b
  have t := constant_iff.mpr sc
  have p : Postulates full everywhere Tests.directed Tests.anchor :=
    full_postulates.mpr ⟨t.a1a,t.a1b,t.a2,t.a3,t.a4,t.a5⟩
  refine ⟨⟨p.complements,p.godAllowed,p.necAllowed,p.a1a,p.a1b,p.a2,p.a3,p.a4⟩,
    p.a5, persist p, ?_⟩
  rw [full_god,everywhere_ex]
  exact miss
end FrameConditions

end Philosophy.Arguments.Ontological
