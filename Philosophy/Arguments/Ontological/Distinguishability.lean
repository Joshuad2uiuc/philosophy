module

public import Philosophy.Arguments.Ontological.Anonymity

@[expose] public section
namespace Philosophy.Arguments.Ontological

/- Compare readings on the very same consequences, including live models.
   A negative cell is a failure of universal consequence. -/
namespace Distinguishability
open ScottKB ScottKB.Admissible ScottKB.Varying PropertyRanges Anonymity

structure Example where
  W : Type
  I : Type
  w0 : W
  i0 : I
  R : Access W
  L : Domain W I
  P : Positive W I
  sym : B R
  sc : Postulates L everywhere R P
  meet : meets L

abbrev Policy := Example → Prop
def base : Policy := fun _ => True
def unnamed : Policy := fun c => anonymous c.L
def param : Policy := fun c => unnamed c ∧ ParamClosed c.L
def whole : Policy := fun c => ∀ p, c.L p
def distinct : Policy :=
  fun c => ∀ w x y, (∀ p, c.L p → (p x w ↔ p y w)) → x = y

def forces (rule target : Policy) := ∀ c, rule c → target c
def t3 : Policy := fun c => valid (box c.R (exAt everywhere (god c.L c.P)))
def one : Policy :=
  fun c => ∀ w x y, god c.L c.P x w → god c.L c.P y w → x = y
def people : Policy := fun c => ∀ x w, nec c.L everywhere c.R x w
def instances : Policy := fun c => recurs c.L c.R
def bearer : Policy := fun c =>
  ∀ w v, c.R w v → ∀ x, god c.L c.P x w → god c.L c.P x v
def individual : Policy := fun c => ∀ p, c.L p → EdgeRigid c.R p
def external : Policy := fun c => Collapse c.R
def repeatTwo : Policy := fun c =>
  ∀ p, c.L p → ∀ w v, c.R w v → two p w → two p v

theorem core (r : Policy) : forces r t3 :=
  fun c _ => necessary c.sc c.sym

theorem separation : forces distinct one := by
  intro c s w x y hx hy
  have obtainPos : ∀ z, god c.L c.P z w → ∀ p, c.L p → p z w → c.P p w := by
    intro z gz p hp a
    exact Classical.byContradiction fun n =>
      gz _ (c.sc.complements _ hp) (c.sc.a1b p hp w n) a
  exact s w x y fun p hp =>
    ⟨fun a => hy p hp (obtainPos _ hx p hp a),
     fun b => hx p hp (obtainPos _ hy p hp b)⟩

theorem all_distinguish : forces whole distinct :=
  fun _ h _ _ y a => (a (fun z _ => z = y) (h _)).mpr rfl

theorem extensional : forces whole external :=
  fun c h f => collapse_on c.sc c.sym f (h _)

theorem proj : forces unnamed people := fun c a => all_bearers c.sc c.sym a
theorem rule_recurs : forces unnamed instances :=
  fun c a => (exact_cost c.meet).mp (proj c a)

theorem rigid : forces param individual :=
  fun c a => param_forces c.sc c.sym a.2
theorem stays : forces individual bearer :=
  fun c h w v e x => (h _ c.sc.godAllowed x w v e).mp
theorem two_stay : forces individual repeatTwo := by
  rintro c h p hp w v e ⟨x,y,d,a,b⟩
  exact ⟨x,y,d,(h p hp x w v e).mp a,(h p hp y w v e).mp b⟩

def zero : Example :=
  ⟨Unit, Unit, (), (), Eq, full, pointed (fun _ => ()), singleton_model.2,
   realize _ (fun w => ⟨w,rfl⟩) (by intro p _ w v e; subst v; exact Iff.rfl)
    (fun _ _ => True.intro) True.intro True.intro,fun _ _ => True.intro⟩

def uniform : Example :=
  ⟨Bool,Bool,true,true,Tests.allR,Blind,pointed A,sym_all,blind_multiplicity.1,
    fun _ h _ _ _ _ =>
      ⟨fun t p hp => (h p hp _ _ _ _).mp (t p hp),
       fun t p hp => (h p hp _ _ _ _).mpr (t p hp)⟩⟩

theorem uniform_ok : param uniform ∧ ¬one uniform ∧ ¬external uniform := by
  have a : anonymous Blind := by
    intro p hp _ _ w v
    constructor
    · rintro ⟨x,h⟩; exact ⟨x,(hp x x w v).mp h⟩
    · rintro ⟨x,h⟩; exact ⟨x,(hp x x w v).mpr h⟩
  have g := blind_multiplicity.2.2 true
  exact ⟨⟨a,blind_multiplicity.2.1⟩,fun k => Bool.noConfusion (k true true false g.1 g.2),
    fun h => Bool.noConfusion (h (fun b => b = true) true rfl false True.intro)⟩

def exceptionCase : Example :=
  ⟨Bool,Bool,true,true,Tests.allR,D,pointed A,sym_all,restricted,without_projection.2.1⟩

theorem exception_ok : distinct exceptionCase ∧ ¬people exceptionCase ∧ ¬instances exceptionCase := by
  have obs : distinct exceptionCase :=
    fun _ _ _ h => (h (fun z _ => z = _) (fun _ _ _ => Iff.rfl)).mpr rfl
  have no : ¬people exceptionCase := fun a => without_projection.2.2 (a false true)
  exact ⟨obs,no,fun a => no ((exact_cost exceptionCase.meet).mpr a)⟩

def turning : Example :=
  ⟨Bool,Bool,true,true,Tests.allR,symmetric,pointed id,sym_all,flip_model,flip_meets⟩
theorem turning_ok : (unnamed turning ∧ distinct turning) ∧ ¬bearer turning ∧ ¬individual turning := by
  have sep : distinct turning := by
    change ∀ (w x y : Bool), (∀ p, symmetric p → (p x w ↔ p y w)) → x = y
    intro w x y h
    have a : (x = w ↔ y = w) := h swap flip_open.1
    cases x <;> cases y <;> cases w <;> simp_all
  have f : ¬bearer turning := fun t => Bool.noConfusion
    ((flip_g true false).mp (t true false True.intro true ((flip_g true true).mpr rfl)))
  exact ⟨⟨flip_exists,sep⟩,f,fun k => f (stays turning k)⟩

theorem pair_counter : ¬forces unnamed repeatTwo := by
  intro h
  obtain ⟨l,p,sc,inc,met,anon⟩ := count_admit
  let c : Example := ⟨Bool,Person,true,.first,Tests.allR,l,p,sym_all,sc,met⟩
  exact counting_changes.2 (h c anon mark (inc mark rfl) true false True.intro counting_changes.1)

theorem all_rows : forces whole param :=
  fun _ h => ⟨fun _ _ => h _,fun _ _ _ => h _⟩

theorem can_separate : distinct zero :=
  all_distinguish zero (fun _ => True.intro)

theorem no_external : ¬external turning :=
  fun col => Bool.noConfusion (col (fun w => w = true) true rfl false True.intro)

/-- Test columns retain the same mathematical content across all five rows. -/
structure Outcome (r : Policy) (u n e b i a : Prop) : Prop where
  compatible : ∃ c, r c
  goal : forces r t3
  unique : forces r one ↔ u
  necessary : forces r people ↔ n
  recur : forces r instances ↔ e
  fixed : forces r bearer ↔ b
  rigid : forces r individual ↔ i
  collapse : forces r external ↔ a

theorem minimal : Outcome base False False False False False False :=
  ⟨⟨zero,True.intro⟩,core _,
   iff_false_intro (fun h => uniform_ok.2.1 (h uniform True.intro)),
   iff_false_intro (fun h => exception_ok.2.1 (h exceptionCase True.intro)),
   iff_false_intro (fun h => exception_ok.2.2 (h exceptionCase True.intro)),
   iff_false_intro (fun h => turning_ok.2.1 (h turning True.intro)),
   iff_false_intro (fun h => turning_ok.2.2 (h turning True.intro)),
   iff_false_intro (fun h => no_external (h turning True.intro))⟩

theorem spatial : Outcome distinct True False False False False False :=
  ⟨⟨zero,can_separate⟩,core _,iff_true_intro separation,
   iff_false_intro (fun h => exception_ok.2.1 (h exceptionCase exception_ok.1)),
   iff_false_intro (fun h => exception_ok.2.2 (h exceptionCase exception_ok.1)),
   iff_false_intro (fun h => turning_ok.2.1 (h turning turning_ok.1.2)),
   iff_false_intro (fun h => turning_ok.2.2 (h turning turning_ok.1.2)),
   iff_false_intro (fun h => no_external (h turning turning_ok.1.2))⟩

theorem projected : Outcome unnamed False True True False False False :=
  ⟨⟨uniform,uniform_ok.1.1⟩,core _,
   iff_false_intro (fun h => uniform_ok.2.1 (h uniform uniform_ok.1.1)),
   iff_true_intro proj,iff_true_intro rule_recurs,
   iff_false_intro (fun h => turning_ok.2.1 (h turning turning_ok.1.1)),
   iff_false_intro (fun h => turning_ok.2.2 (h turning turning_ok.1.1)),
   iff_false_intro (fun h => no_external (h turning turning_ok.1.1))⟩

theorem parameterized : Outcome param False True True True True False :=
  ⟨⟨uniform,uniform_ok.1⟩,core _,
   iff_false_intro (fun h => uniform_ok.2.1 (h uniform uniform_ok.1)),
   iff_true_intro (fun c a => proj c a.1),iff_true_intro (fun c a => rule_recurs c a.1),
   iff_true_intro (fun c a => stays c (rigid c a)),iff_true_intro rigid,
   iff_false_intro (fun h => uniform_ok.2.2 (h uniform uniform_ok.1))⟩

theorem unrestricted : Outcome whole True True True True True True :=
  ⟨⟨zero,fun _ => True.intro⟩,core _,
   iff_true_intro (fun c a => separation c (all_distinguish c a)),
   iff_true_intro (fun c a => proj c (all_rows c a).1),
   iff_true_intro (fun c a => rule_recurs c (all_rows c a).1),
   iff_true_intro (fun c a => stays c (rigid c (all_rows c a))),
   iff_true_intro (fun c a => rigid c (all_rows c a)),iff_true_intro extensional⟩
end Distinguishability

end Philosophy.Arguments.Ontological
