module

public import Philosophy.Arguments.Ontological.ScottKB

@[expose] public section
namespace Philosophy.Arguments.Ontological

/-! A semantic experiment over ScottKB.Admissible. Fixed individual domain.
Range restrictions are alternative hypotheses. No claim of historical attribution. -/
namespace PropertyRanges
open ScottKB ScottKB.Varying ScottKB.Admissible

variable {W I : Type} {R : Access W} {P : Positive W I} {H : Domain W I}

def Serial (r : Access W) := ∀ w, ∃ v, r w v
def Supports (seed : Domain W I) (r : Access W) : Prop :=
  ∃ (h : Domain W I) (pos : Positive W I),
    Postulates h everywhere r pos ∧ ∀ p, seed p → h p

-- Stability evaluated along one selected occupant per world.
def Along (r : Access W) (a : W → I) : Domain W I :=
  fun p => ∀ w v, r w v → (p (a w) w ↔ p (a v) v)

theorem serial (sc : Postulates H everywhere R P) : Serial R := by
  intro w
  obtain ⟨v,e,_⟩ := possible sc sc.godAllowed (sc.a3 w)
  exact ⟨v,e⟩

theorem choose_row (sc : Postulates H everywhere R P) (sym : B R) :
    ∃ a : W → I, ∀ p, H p → Along R a p := by
  have existsG : ∀ w, ∃ x, god H P x w := by
    intro w
    obtain ⟨v,e⟩ := serial sc w
    obtain ⟨x,_,gx⟩ := necessary sc sym v w (sym w v e)
    exact ⟨x,gx⟩
  let a := fun w => Classical.choose (existsG w)
  have g : ∀ w, god H P (a w) w := fun w => Classical.choose_spec (existsG w)
  refine ⟨a, ?_⟩
  intro p hp w v edge
  exact ⟨fun hw => (essential sc (g w)).2 p hp hw v edge (a v) True.intro (g v),
    fun hv => (essential sc (g v)).2 p hp hv w (sym w v edge) (a w) True.intro (g w)⟩

-- A sufficient condition for the converse that can also be used on subranges.
theorem realize (a : W → I) (sr : Serial R)
    (stable : ∀ p, H p → Along R a p)
    (complement : ∀ p, H p → H (neg p))
    (gOK : H (god H (pointed a))) (nOK : H (nec H everywhere R)) :
    Postulates H everywhere R (pointed a) := by
  refine ⟨complement,gOK,nOK,fun _ _ _ h => h,fun _ _ _ h => h,?_,?_,?_,?_⟩
  · intro p q hp hq w pos imp
    obtain ⟨v,e⟩ := sr w
    exact (stable q hq w v e).mpr (imp v e (a v) True.intro ((stable p hp w v e).mp pos))
  · exact fun _ _ _ h => h
  · exact fun p hp w pos v e => (stable p hp w v e).mp pos
  · exact fun w p hp ess v e => ⟨a v,True.intro,(stable p hp w v e).mp ess.1⟩

theorem along_model (a : W → I) (sr : Serial R) :
    Postulates (Along R a) everywhere R (pointed a) := by
  have g : ∀ w, god (Along R a) (pointed a) (a w) w := fun _ _ _ h => h
  have n : ∀ w, nec (Along R a) everywhere R (a w) w :=
    fun w _ hp ess v e => ⟨a v,True.intro,(hp w v e).mp ess.1⟩
  exact realize a sr (fun _ h => h) (fun _ h w v e => not_congr (h w v e))
    (fun w v _ => iff_of_true (g w) (g v)) (fun w v _ => iff_of_true (n w) (n v))

theorem range_criterion (seed : Domain W I) (sym : B R) :
    Supports seed R ↔ Serial R ∧ ∃ a : W → I, ∀ p, seed p → Along R a p := by
  constructor
  · rintro ⟨_, _, sc, inc⟩
    obtain ⟨a,h⟩ := choose_row sc sym
    exact ⟨serial sc,a,fun p hp => h p (inc p hp)⟩
  · rintro ⟨sr,a,h⟩
    exact ⟨_,_,along_model a sr,h⟩

-- Two individuals. Only the second one's entire row is stable.
def A : Bool → Bool := fun _ => true
def D : Domain Bool Bool := Along Tests.allR A
def Q : Property Bool Bool := fun x w => x = false ∧ w = true
theorem restricted : Postulates D everywhere Tests.allR (pointed A) :=
  along_model A (fun w => ⟨w,True.intro⟩)
theorem allowed : D Q := by
  intro w v _
  simp [Q,A]
theorem changes : ex Q true ∧ ¬ ex Q false :=
  ⟨⟨false,rfl,rfl⟩,fun ⟨_,_,h⟩ => Bool.noConfusion h⟩
theorem changes_at : Q false true ∧ ¬ Q false false :=
  ⟨⟨rfl,rfl⟩,fun h => Bool.noConfusion h.2⟩

-- Counterpressure: restoring the parameter abstraction λz. p x (no quantifier).
def ParamClosed (h : Domain W I) : Prop :=
  ∀ p, h p → ∀ x, h (fun _ => p x)
def EdgeRigid (r : Access W) : Domain W I :=
  fun p => ∀ x w v, r w v → (p x w ↔ p x v)

theorem param_forces (sc : Postulates H everywhere R P) (sym : B R)
    (closed : ParamClosed H) : ∀ p, H p → EdgeRigid R p := by
  intro p hp x w v e
  have h := collapse_on sc sym (p x) (closed p hp x)
  exact ⟨fun f => h w f v e,fun f => h v f w (sym w v e)⟩

theorem rigid_range (i : I) (sr : Serial R) :
    Postulates (EdgeRigid R) everywhere R (pointed (fun _ => i)) := by
  have n : ∀ (x : I) w, nec (EdgeRigid R) everywhere R x w :=
    fun x w _ hp ess v e => ⟨x,True.intro,(hp x w v e).mp ess.1⟩
  apply realize _ sr (fun _ h => h i) (fun _ h x w v e => not_congr (h x w v e))
  · intro x w v e
    exact ⟨fun g p hp pos => (hp x w v e).mp (g p hp ((hp i w v e).mpr pos)),
      fun g p hp pos => (hp x w v e).mpr (g p hp ((hp i w v e).mp pos))⟩
  · exact fun x w v _ => iff_of_true (n x w) (n x v)

theorem parameter_criterion (i : I) (seed : Domain W I) (sym : B R) :
    (∃ (h : Domain W I) (pos : Positive W I),
      Postulates h everywhere R pos ∧ ParamClosed h ∧ ∀ p, seed p → h p) ↔
    Serial R ∧ ∀ p, seed p → EdgeRigid R p := by
  constructor
  · rintro ⟨_,_,sc,c,inc⟩
    exact ⟨serial sc,fun p hp => param_forces sc sym c p (inc p hp)⟩
  · rintro ⟨sr,inc⟩
    exact ⟨_,_,rigid_range i sr,fun _ hp x _ => hp x,inc⟩

theorem no_repair_by_changing_positivity {h : Domain Bool Bool} {pos : Positive Bool Bool}
    (sc : Postulates h everywhere Tests.allR pos) (hq : h Q) :
    ¬ ParamClosed h ∧ ¬ h (fun _ => ex Q) := by
  have sym : B Tests.allR := fun _ _ _ => True.intro
  exact ⟨fun c => changes_at.2 ((param_forces sc sym c Q hq false true false True.intro).mp changes_at.1),
    fun abs => changes.2 (collapse_on sc sym (ex Q) abs true changes.1 false True.intro)⟩

-- A fixed family, as opposed to a world-dependent membership condition.
theorem fixed_conjunction {a : W → I} (F : Property W I → Prop)
    (hf : ∀ p, F p → Along R a p) :
    Along R a (fun x w => ∀ p, F p → p x w) :=
  fun w v e => ⟨fun h p m => (hf p m w v e).mp (h p m),
    fun h p m => (hf p m w v e).mpr (h p m)⟩

theorem distinguished (i : I) (r : Access W) (x : I) (w : W) :
    god (Along r (fun _ => i)) (pointed (fun _ => i)) x w ↔ x = i := by
  constructor
  · intro g
    exact g (fun y _ => y = i) (fun _ _ _ => Iff.rfl) rfl
  · rintro rfl
    exact fun _ _ h => h

-- Removing the separating predicates can preserve the postulates but lose identity.
def Blind : Domain Bool Bool := fun p => ∀ x y w v, p x w ↔ p y v
theorem blind_multiplicity :
    Postulates Blind everywhere Tests.allR (pointed A) ∧
    ParamClosed Blind ∧
    ∀ w, god Blind (pointed A) true w ∧ god Blind (pointed A) false w := by
  have g : ∀ x w, god Blind (pointed A) x w :=
    fun x w _ hp pos => (hp (A w) x w w).mp pos
  have n : ∀ x w, nec Blind everywhere Tests.allR x w :=
    fun x w _ hp ess v _ => ⟨x,True.intro,(hp x x w v).mp ess.1⟩
  refine ⟨?_,fun _ hp x _ _ => hp x x,fun w => ⟨g true w,g false w⟩⟩
  exact realize A (fun w => ⟨w,True.intro⟩) (fun _ h w v _ => h (A w) (A v) w v)
    (fun _ h x y w v => not_congr (h x y w v))
    (fun x y w v => iff_of_true (g x w) (g y v))
    (fun x y w v => iff_of_true (n x w) (n y v))

-- A selective restriction can admit the two lifts concerning divine
-- existence even though it excludes a changing existential lift.
theorem divine_lifts :
    D (fun _ => ex (god D (pointed A))) ∧
    D (fun _ => box Tests.allR (ex (god D (pointed A)))) := by
  have g : ∀ w, ex (god D (pointed A)) w :=
    fun w => ⟨A w,fun _ _ h => h⟩
  have n : ∀ w, box Tests.allR (ex (god D (pointed A))) w :=
    fun _ v _ => g v
  exact ⟨fun w v _ => iff_of_true (g w) (g v),
         fun w v _ => iff_of_true (n w) (n v)⟩

-- A merely syntactic test for occurrence of the bound variable fails:
-- this predicate mentions z, yet has exactly the forbidden extension.
theorem dummy_guard {h : Domain Bool Bool} {pos : Positive Bool Bool}
    (sc : Postulates h everywhere Tests.allR pos) (hq : h Q) :
    ¬ h (fun z w => z = z ∧ ex Q w) := by
  have same : (fun (z : Bool) w => z = z ∧ ex Q w) = (fun _ => ex Q) := by
    funext z w
    exact propext ⟨And.right,fun e => ⟨rfl,e⟩⟩
  rw [same]
  exact (no_repair_by_changing_positivity sc hq).2

theorem constant_predicates (r : Access W) (a : W → I) (b : Prop) :
    Along r a (fun _ _ => b) := fun _ _ _ => Iff.rfl

-- Does the positivity of necessary existence already have the strength of
-- the conclusion, relative to the *other* postulates? Make the assumption
-- package visible. No assumption here says that everyone has an essence.
structure Prior (d : Domain W I) (r : Access W) (pos : Positive W I) : Prop where
  complement : ∀ p, d p → d (neg p)
  admitG : d (god d pos)
  admitN : d (nec d everywhere r)
  oneA : ∀ p, d p → ∀ w, pos (neg p) w → ¬ pos p w
  oneB : ∀ p, d p → ∀ w, ¬ pos p w → pos (neg p) w
  two : ∀ p q, d p → d q → ∀ w, pos p w → entailsAt everywhere r p q w → pos q w
  three : valid (pos (god d pos))
  four : ∀ p, d p → ∀ w, pos p w → box r (pos p) w

theorem fifth_iff (s : Prior H R P) (sym : B R) :
    valid (P (nec H everywhere R)) ↔ valid (box R (exAt everywhere (god H P))) := by
  constructor
  · intro five
    exact necessary ⟨s.complement,s.admitG,s.admitN,s.oneA,s.oneB,s.two,s.three,s.four,five⟩ sym
  · intro goal w
    apply s.two _ _ s.admitG s.admitN w (s.three w)
    intro v _ x _ gx p hp ess u vu
    have pp : P p v := Classical.byContradiction fun hn =>
      gx _ (s.complement p hp) (s.oneB p hp v hn) ess.1
    obtain ⟨y,ey,gy⟩ := goal v u vu
    exact ⟨y,ey,gy p hp (s.four p hp v pp u vu)⟩

theorem negative_control :
    Prior full Tests.allR Tests.anchor ∧ B Tests.allR ∧
    ¬ valid (Tests.anchor (nec full everywhere Tests.allR)) ∧
    ¬ valid (box Tests.allR (exAt everywhere (god full Tests.anchor))) := by
  obtain ⟨a,b,c,d,e,_,sym,miss,_⟩ := Tests.omit_a5
  have s : Prior full Tests.allR Tests.anchor :=
    ⟨fun _ _ => True.intro, True.intro, True.intro, fun p _ => a p,
     fun p _ => b p, fun p q _ _ w hp imp => c p q w hp (fun v t x => imp v t x True.intro),
     by rw [full_god]; exact d, fun p _ => e p⟩
  have no : ¬ valid (box Tests.allR (exAt everywhere (god full Tests.anchor))) := by
    rw [full_god]
    intro h
    apply miss
    intro w v e'
    obtain ⟨x,_,g⟩ := h w v e'
    exact ⟨x,g⟩
  exact ⟨s,sym,fun h => no ((fifth_iff s sym).mp h),no⟩

theorem fifth_iff_positive (s : Prior H R P) (sym : B R) :
    valid (P (nec H everywhere R)) ↔
    ∀ p, H p → ∀ w, P p w → box R (ex p) w := by
  rw [fifth_iff s sym]
  constructor
  · intro h p hp w pos v edge
    obtain ⟨x,_,gx⟩ := h w v edge
    exact ⟨x,gx p hp (s.four p hp w pos v edge)⟩
  · intro h w v edge
    obtain ⟨x,gx⟩ := h _ s.admitG w (s.three w) v edge
    exact ⟨x,True.intro,gx⟩

end PropertyRanges

end Philosophy.Arguments.Ontological
