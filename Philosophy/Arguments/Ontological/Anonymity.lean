module

public import Philosophy.Arguments.Ontological.PropertyRanges

@[expose] public section
namespace Philosophy.Arguments.Ontological

/- Fixed, inhabited domain, symmetric accessibility. All closure conditions
   below are hypotheses on a reconstruction of the property quantifier. -/
namespace Anonymity
open ScottKB ScottKB.Admissible ScottKB.Varying PropertyRanges
variable {W I : Type} {R : Access W} {P : Positive W I} {H S : Domain W I}

/-- Two individuals have the same primitive profile. -/
def alike (s : Domain W I) (x : I) (w : W) (y : I) (v : W) :=
  ∀ p, s p → (p x w ↔ p y v)

def covers (s : Domain W I) (r : Access W) :=
  ∀ w v, r w v → ∀ x, ∃ y, alike s x w y v

def meets (h : Domain W I) :=
  ∀ (f : Property W I → Prop), (∀ p, f p → h p) →
    h (fun x w => ∀ p, f p → p x w)

def anonymous (h : Domain W I) :=
  ∀ p, h p → h (fun _ => ex p)

def admits (s : Domain W I) (r : Access W) :=
  ∃ h pos, Postulates h everywhere r pos ∧ (∀ p, s p → h p) ∧ meets h ∧ anonymous h

theorem cover (sc : Postulates H everywhere R P) (sym : B R)
    (inc : ∀ p, S p → H p) (con : meets H) (project : anonymous H) : covers S R := by
  intro w v edge x
  let f : Property W I → Prop := fun p => H p ∧ p x w
  let desc : Property W I := fun y u => ∀ p, f p → p y u
  have hd : H desc := con f (fun _ h => h.1)
  have exw : ex desc w := ⟨x,fun _ h => h.2⟩
  obtain ⟨y,hy⟩ := collapse_on sc sym (ex desc) (project desc hd) w exw v edge
  refine ⟨y, fun p hp => ⟨fun a => hy p ⟨inc p hp,a⟩, ?_⟩⟩
  intro b
  exact Classical.byContradiction fun n => hy (neg p) ⟨sc.complements p (inc p hp),n⟩ b

/-- Roster of realized profiles, without counts, names or order. -/
abbrev Code (W I : Type) := Property W I → Prop
def profile (s : Domain W I) (x : I) (w : W) : Code W I := fun p => s p ∧ p x w
def roster (s : Domain W I) (w : W) (c : Code W I) := ∃ x, profile s x w = c

theorem same (x y : I) (w v : W) :
    alike S x w y v ↔ profile S x w = profile S y v := by
  constructor
  · intro h
    funext p
    exact propext ⟨fun t => ⟨t.1,(h p t.1).mp t.2⟩,fun t => ⟨t.1,(h p t.1).mpr t.2⟩⟩
  · intro h p hp
    have e : (S p ∧ p x w) ↔ (S p ∧ p y v) := Iff.of_eq (congrFun h p)
    exact ⟨fun a => (e.mp ⟨hp,a⟩).2,fun b => (e.mpr ⟨hp,b⟩).2⟩

theorem subset (m : covers S R) {w v : W} (e : R w v) (c : Code W I)
    (t : roster S w c) : roster S v c := by
  obtain ⟨x,rfl⟩ := t
  obtain ⟨y,h⟩ := m w v e x
  exact ⟨y,((same x y w v).mp h).symm⟩

theorem equal_roster (m : covers S R) (sym : B R) {w v : W} (e : R w v) :
    roster S w = roster S v :=
  funext fun c => propext ⟨subset m e c,subset m (sym _ _ e) c⟩

theorem select (i : I) (m : covers S R) (sym : B R) :
    ∃ a : W → I, ∀ w v, R w v → alike S (a w) w (a v) v := by
  let pick : (T : Code W I → Prop) → (∃ c, T c) → Code W I :=
    fun _ h => Classical.choose h
  have existsCode : ∀ w, ∃ c, roster S w c := fun w => ⟨_,i,rfl⟩
  let tag := fun w => pick (roster S w) (existsCode w)
  have realized : ∀ w, roster S w (tag w) := fun w => Classical.choose_spec (existsCode w)
  let a := fun w => Classical.choose (realized w)
  have row : ∀ w, profile S (a w) w = tag w := fun w => Classical.choose_spec (realized w)
  have congr : ∀ (x y : Code W I → Prop), x = y → ∀ (hx : ∃ c, x c) (hy : ∃ c, y c),
      pick x hx = pick y hy := by
    intro x y h; subst y; intro _ _; rfl
  exact ⟨a, fun w v e => (same _ _ _ _).mpr
    ((row w).trans ((congr _ _ (equal_roster m sym e) _ _).trans (row v).symm))⟩

def invariant (s : Domain W I) (r : Access W) : Domain W I :=
  fun p => ∀ w v, r w v → ∀ x y, alike s x w y v → (p x w ↔ p y v)

theorem invariant_meets : meets (invariant S R) :=
  fun _ ok _ _ e x y h =>
    ⟨fun t p member => (ok p member _ _ e x y h).mp (t p member),
     fun t p member => (ok p member _ _ e x y h).mpr (t p member)⟩

theorem transfers (m : covers S R) {p : Property W I} (hp : invariant S R p)
    {w v : W} (e : R w v) (h : ex p w) : ex p v := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := m w v e x
  exact ⟨y,(hp _ _ e _ _ hy).mp hx⟩

theorem invariant_projects (m : covers S R) (sym : B R) : anonymous (invariant S R) :=
  fun _ hp _ _ e _ _ _ => ⟨transfers m hp e,transfers m hp (sym _ _ e)⟩

theorem all_necessary (m : covers S R) (x : I) (w : W) :
    nec (invariant S R) everywhere R x w := by
  intro p hp ess v e
  obtain ⟨y,h⟩ := m w v e x
  exact ⟨y,True.intro,(hp w v e x y h).mp ess.1⟩

theorem build (m : covers S R) (sr : Serial R) {a : W → I}
    (pick : ∀ w v, R w v → alike S (a w) w (a v) v) :
    Postulates (invariant S R) everywhere R (pointed a) := by
  apply realize a sr (fun _ hp _ _ e => hp _ _ e _ _ (pick _ _ e))
    (fun _ hp w v e x y h => not_congr (hp w v e x y h))
  · intro w v e x y h
    exact ⟨fun t p hp hv =>
      (hp _ _ e _ _ h).mp (t p hp ((hp _ _ e _ _ (pick _ _ e)).mpr hv)),
      fun t p hp hw =>
      (hp _ _ e _ _ h).mpr (t p hp ((hp _ _ e _ _ (pick _ _ e)).mp hw))⟩
  · exact fun w v _ x y _ => iff_of_true (all_necessary m x w) (all_necessary m y v)

theorem criterion (i : I) (sym : B R) :
    admits S R ↔ Serial R ∧ covers S R := by
  constructor
  · rintro ⟨_,_,sc,inc,con,project⟩
    exact ⟨serial sc, cover sc sym inc con project⟩
  · rintro ⟨sr,m⟩
    obtain ⟨a,pick⟩ := select i m sym
    exact ⟨_,_,build m sr pick,fun p hp _ _ _ _ _ h => h p hp,
      invariant_meets,invariant_projects m sym⟩

def tags (s : Domain W I) := ∀ i, s (fun x _ => x = i)

theorem identifiable (names : tags S) :
    covers S R ↔ ∀ p, S p → EdgeRigid R p := by
  constructor
  · intro m p hp x w v e
    obtain ⟨y,h⟩ := m w v e x
    have hy : y = x := (h _ (names x)).mp rfl
    subst y
    exact h p hp
  · exact fun h w v e x => ⟨x,fun p hp => h p hp x w v e⟩

theorem named (i : I) (sym : B R) (names : tags S) :
    admits S R ↔ ∃ h pos, Postulates h everywhere R pos ∧ ParamClosed h ∧
      ∀ p, S p → h p := by
  rw [criterion i sym,parameter_criterion i S sym,identifiable names]

/-- The cost applies even to ranges not chosen in the construction above. -/
theorem all_bearers (sc : Postulates H everywhere R P) (sym : B R) (a : anonymous H) :
    ∀ x w, nec H everywhere R x w := by
  intro x w p hp ess v edge
  obtain ⟨y,t⟩ := collapse_on sc sym (ex p) (a p hp) w ⟨x,ess.1⟩ v edge
  exact ⟨y,True.intro,t⟩

theorem sym_all : B Tests.allR := fun _ _ _ => True.intro
theorem ser_all : Serial Tests.allR := fun w => ⟨w,True.intro⟩
def singleton (p : Property W I) : Domain W I := fun q => q = p

theorem easy {p : Property W I}
    (h : ∀ w v, R w v → ∀ x, ∃ y, p x w ↔ p y v) :
    covers (singleton p) R := by
  intro w v e x
  obtain ⟨y,a⟩ := h w v e x
  refine ⟨y,?_⟩
  rintro _ rfl
  exact a

def swap : Property Bool Bool := fun x w => x = w

theorem move : admits (singleton swap) Tests.allR := by
  apply (criterion false sym_all).mpr
  refine ⟨ser_all,easy ?_⟩
  intro w v _ x
  by_cases eq : x = w
  · exact ⟨v,iff_of_true eq rfl⟩
  · exact ⟨!v,iff_of_false eq (by cases v <;> simp [swap])⟩

theorem named_excludes :
    ¬ ∃ h pos, Postulates h everywhere Tests.allR pos ∧ ParamClosed h ∧
      ∀ p, singleton swap p → h p := by
  intro hx
  have h := ((parameter_criterion false _ sym_all).mp hx).2 swap rfl
  exact Bool.noConfusion ((h true true false True.intro).mp rfl)

theorem necessary_with_change :
    ∃ h pos, Postulates h everywhere Tests.allR pos ∧
      valid (box Tests.allR (exAt everywhere (god h pos))) ∧
      (∀ x w, nec h everywhere Tests.allR x w) ∧
      h swap ∧ swap true true ∧ ¬ swap true false := by
  obtain ⟨h,pos,sc,inc,_,a⟩ := move
  exact ⟨h,pos,sc,necessary sc sym_all,all_bearers sc sym_all a,inc _ rfl,
    rfl,fun eq => Bool.noConfusion eq⟩

theorem outsider_rejected : ¬ admits (singleton Q) Tests.allR := by
  rintro ⟨_,_,sc,inc,_,a⟩
  exact changes.2 (collapse_on sc sym_all (ex Q) (a Q (inc Q rfl)) true changes.1 false True.intro)

theorem outsider_accepted : Supports (singleton Q) Tests.allR :=
  ⟨D,pointed A,restricted,by rintro _ rfl; exact allowed⟩

/- Each of two features has instances at both worlds. Only their
   correlation changes. -/
def still : Property Bool Bool := fun x _ => x = true
def both : Domain Bool Bool := fun p => p = swap ∨ p = still
theorem separate : admits (singleton still) Tests.allR := by
  apply (criterion true sym_all).mpr
  exact ⟨ser_all,easy (fun _ _ _ x => ⟨x,Iff.rfl⟩)⟩

theorem together : ¬ admits both Tests.allR := by
  intro h
  obtain ⟨y,hy⟩ := ((criterion true sym_all).mp h).2 true false True.intro true
  have h1 : y = false := (hy swap (.inl rfl)).mp rfl
  have h2 : y = true := (hy still (.inr rfl)).mp rfl
  exact Bool.noConfusion (h1.symm.trans h2)

/- Returning to the fifth assumption. The step from Scott's special bearer to
   every bearer needs projection, but it does not need arbitrary meets. -/
theorem price (s : Prior H R P) (sym : B R) (a : anonymous H) :
    valid (P (nec H everywhere R)) ↔ ∀ x w, nec H everywhere R x w := by
  constructor
  · intro five
    exact all_bearers ⟨s.complement,s.admitG,s.admitN,s.oneA,s.oneB,s.two,s.three,s.four,five⟩ sym a
  · intro every w
    exact s.two _ _ s.admitG s.admitN w (s.three w) (fun v _ x _ _ => every x v)

theorem test_fifth (s : Prior H R P) (sym : B R) (a : anonymous H) :
    valid (box R (exAt everywhere (god H P))) ↔ ∀ x w, nec H everywhere R x w :=
  (fifth_iff s sym).symm.trans (price s sym a)

theorem without_fifth :
    Prior full Tests.allR Tests.anchor ∧ anonymous (full (W := Bool) (I := Unit)) ∧
    ¬ (∀ (x : Unit) w, nec full everywhere Tests.allR x w) :=
  ⟨negative_control.1,fun _ _ => True.intro,fun each =>
    negative_control.2.2.1 ((price negative_control.1 sym_all (fun _ _ => True.intro)).mpr each)⟩

/-- With the restricted model's earlier outsider feature, the outsider's
    singleton feature is an essence there. It need not recur elsewhere. -/
theorem without_projection :
    Postulates D everywhere Tests.allR (pointed A) ∧ meets D ∧
    ¬ nec D everywhere Tests.allR false true := by
  refine ⟨restricted,fun f hf => fixed_conjunction f hf,?_⟩
  intro n
  have sing : essence D everywhere Tests.allR Q false true := by
    refine ⟨changes_at.1,?_⟩
    intro p _ h v _ y _ poss
    obtain ⟨rfl,rfl⟩ := poss
    exact h
  obtain ⟨x,_,h⟩ := n Q allowed sing false True.intro
  exact changes.2 ⟨x,h⟩

/- A sentence containing equality can distinguish two instances from one
   without a rigid name. Our anonymous fragment omits this operation. -/
def two (p : Property W I) : Sentence W := fun w => ∃ x y, x ≠ y ∧ p x w ∧ p y w
def counts (h : Domain W I) := ∀ p, h p → h (fun _ => two p)
inductive Person where | first | second | third deriving DecidableEq

def mark : Property Bool Person
  | .first,_ => True
  | .second,w => w = true
  | .third,_ => False

theorem count_admit : admits (singleton mark) Tests.allR := by
  apply (criterion Person.first sym_all).mpr
  refine ⟨ser_all,easy ?_⟩
  intro w v _ x
  by_cases h : mark x w
  · exact ⟨.first,iff_of_true h True.intro⟩
  · exact ⟨.third,iff_of_false h id⟩

theorem counting_changes : two mark true ∧ ¬ two mark false := by
  refine ⟨⟨.first,.second,by decide,True.intro,rfl⟩,?_⟩
  have only : ∀ x, mark x false → x = .first := by
    intro x h; cases x
    · rfl
    · exact Bool.noConfusion h
    · contradiction
  rintro ⟨x,y,d,a,b⟩
  exact d ((only x a).trans (only y b).symm)

theorem count_rejected {h : Domain Bool Person} {p : Positive Bool Person}
    (sc : Postulates h everywhere Tests.allR p) (hm : h mark) : ¬ counts h :=
  fun cl => counting_changes.2 (collapse_on sc sym_all _ (cl mark hm) true counting_changes.1 false True.intro)

def boxed (p : Property W I) (r : Access W) : Property W I :=
  fun x w => ∀ v, r w v → p x v
def modals (h : Domain W I) (r : Access W) := ∀ p, h p → h (boxed p r)
inductive Stage where | start | mid | last deriving DecidableEq
def near : Access Stage := fun w v => w = v ∨ w = .mid ∨ v = .mid
theorem near_sym : B near := by
  intro w v e
  rcases e with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr h)
  · exact .inr (.inl h)

def late : Property Stage Bool := fun x w => x = decide (w = .last)
theorem late_admit : admits (singleton late) near := by
  apply (criterion true near_sym).mpr
  refine ⟨fun w => ⟨w,.inl rfl⟩,easy ?_⟩
  intro w v _ x
  by_cases h : late x w
  · exact ⟨decide (v = .last),iff_of_true h rfl⟩
  · exact ⟨!(decide (v = .last)),iff_of_false h (by cases v <;> simp [late])⟩

theorem path_test : ex (boxed late near) .start ∧ ¬ ex (boxed late near) .mid := by
  constructor
  · refine ⟨false,?_⟩
    intro v e
    cases v <;> simp_all [near,late]
  · rintro ⟨x,h⟩
    have h1 : x = false := h .start (.inr (.inl rfl))
    have h2 : x = true := h .last (.inr (.inl rfl))
    exact Bool.noConfusion (h1.symm.trans h2)

theorem modal_rejected {h : Domain Stage Bool} {p : Positive Stage Bool}
    (sc : Postulates h everywhere near p) (ha : anonymous h) (hl : h late) :
    ¬ modals h near :=
  fun cl => path_test.2 (collapse_on sc near_sym _ (ha _ (cl late hl)) .start path_test.1 .mid (.inr (.inr rfl)))

/- Is the swap an artifact of dropping the last two operations? -/
def symmetric : Domain Bool Bool := fun p => ∀ x w, p x w ↔ p (!x) (!w)

theorem flip_stable {p : Property Bool Bool} (hp : symmetric p) :
    Along Tests.allR id p := by
  intro w v _
  cases w <;> cases v
  · exact Iff.rfl
  · exact hp false false
  · exact hp true true
  · exact Iff.rfl

theorem flip_g (x w : Bool) : god symmetric (pointed id) x w ↔ x = w := by
  have ok : symmetric swap := by
    intro i u; cases i <;> cases u <;> simp [swap]
  exact ⟨fun g => g swap ok rfl,by rintro rfl _ _ h; exact h⟩

theorem flip_n (x w : Bool) : nec symmetric everywhere Tests.allR x w := by
  intro q h ess v _
  by_cases e : v = w
  · exact ⟨x,True.intro,e.symm ▸ ess.1⟩
  · have h' : v = !w := by cases w <;> cases v <;> simp_all
    exact ⟨!x,True.intro,h'.symm ▸ (h x w).mp ess.1⟩

theorem flip_model : Postulates symmetric everywhere Tests.allR (pointed id) := by
  apply realize id ser_all (fun _ h => flip_stable h) (fun _ h x w => not_congr (h x w))
  · intro x w
    rw [flip_g,flip_g]
    cases x <;> cases w <;> simp
  · exact fun x w => iff_of_true (flip_n x w) (flip_n _ _)

theorem flip_meets : meets symmetric :=
  fun _ ok x w => ⟨fun t p h => (ok p h x w).mp (t p h),
    fun t p h => (ok p h x w).mpr (t p h)⟩

theorem flip_exists : anonymous symmetric := by
  intro p hp _ w
  have f : ∀ t, ex p t → ex p (!t) := by
    rintro t ⟨x,h⟩
    exact ⟨!x,(hp x t).mp h⟩
  exact ⟨f w,by intro h; simpa only [Bool.not_not] using f (!w) h⟩

theorem flip_counts : counts symmetric := by
  intro p hp _ w
  have f : ∀ t, two p t → two p (!t) := by
    rintro t ⟨x,y,n,a,b⟩
    refine ⟨!x,!y,?_,(hp x t).mp a,(hp y t).mp b⟩
    intro e
    exact n (by simpa only [Bool.not_not] using congrArg Bool.not e)
  exact ⟨f w,by intro h; simpa only [Bool.not_not] using f (!w) h⟩

theorem flip_box : modals symmetric Tests.allR := by
  intro p hp x w
  have f : ∀ i t, boxed p Tests.allR i t → boxed p Tests.allR (!i) (!t) := by
    intro i t h v _
    simpa only [Bool.not_not] using (hp i (!v)).mp (h (!v) True.intro)
  exact ⟨f _ _,by intro h; simpa only [Bool.not_not] using f (!x) (!w) h⟩

theorem flip_open : symmetric swap ∧ ¬ EdgeRigid Tests.allR swap ∧ ¬ ParamClosed symmetric := by
  have ok : symmetric swap := by intro i u; cases i <;> cases u <;> simp [swap]
  have n : ¬ EdgeRigid Tests.allR swap := fun a => Bool.noConfusion ((a true true false True.intro).mp rfl)
  exact ⟨ok,n,fun c => n (param_forces flip_model sym_all c _ ok)⟩

/- What actually explains the price? Remove positivity and symmetry.
   A fixed intersection of all features of this bearer is itself an
   essence at this world. -/
def description (h : Domain W I) (x : I) (w : W) : Property W I :=
  fun y v => ∀ p, h p ∧ p x w → p y v

theorem desc_essence (h : Domain W I) (x : I) (w : W) (r : Access W) :
    essence h everywhere r (description h x w) x w :=
  ⟨fun _ a => a.2, fun q hq t _ _ _ _ desc => desc q ⟨hq,t⟩⟩

def recurs (h : Domain W I) (r : Access W) :=
  ∀ p, h p → ∀ w, ex p w → box r (ex p) w

theorem exact_cost (closed : meets H) :
    (∀ x w, nec H everywhere R x w) ↔ recurs H R := by
  constructor
  · rintro e p hp w ⟨x,hx⟩ v edge
    have hd : H (description H x w) :=
      closed (fun q => H q ∧ q x w) fun _ h => h.1
    obtain ⟨y,_,t⟩ := e x w _ hd (desc_essence H x w R) v edge
    exact ⟨y,t p ⟨hp,hx⟩⟩
  · intro e x w p hp ess v edge
    obtain ⟨y,h⟩ := e p hp w ⟨x,ess.1⟩ v edge
    exact ⟨y,True.intro,h⟩

theorem all_profiles (closed : meets H) (compl : ∀ p, H p → H (neg p)) :
    (∀ x w, nec H everywhere R x w) ↔ covers H R := by
  rw [exact_cost closed]
  constructor
  · intro e w v edge x
    have hd : H (description H x w) :=
      closed (fun q => H q ∧ q x w) fun _ h => h.1
    obtain ⟨y,h⟩ := e _ hd w ⟨x,fun _ a => a.2⟩ v edge
    exact ⟨y,fun p hp => ⟨fun t => h p ⟨hp,t⟩,fun t =>
      Classical.byContradiction fun n => h (neg p) ⟨compl p hp,n⟩ t⟩⟩
  · rintro m p hp w ⟨x,hx⟩ v edge
    obtain ⟨y,h⟩ := m w v edge x
    exact ⟨y,(h p hp).mp hx⟩

theorem whole_returns (s : Prior H R P) (sym : B R) (a : anonymous H) (cl : meets H) :
    valid (box R (exAt everywhere (god H P))) ↔ covers H R :=
  (test_fifth s sym a).trans (all_profiles cl s.complement)
end Anonymity

end Philosophy.Arguments.Ontological
