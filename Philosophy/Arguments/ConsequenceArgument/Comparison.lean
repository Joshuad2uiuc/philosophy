module

public import Philosophy.Arguments.ConsequenceArgument.Reconstruction

/-!
# Van Inwagen — The consequence argument

Contingency does not by itself put it within someone’s power to act so that the actual laws
would be false.
-/

@[expose] public section
namespace Philosophy.Arguments.ConsequenceArgument

namespace Comparison
open Reconstruction
variable {W I A : Type} (m : Menu W I A) (H L : Region W)

theorem weak_test (d : DeterminismAt m.actual H L) (h : m.EveryAct H) (l : L m.actual) :
    m.CounterN L ↔ ∀ i a, m.available i a → m.outcomes i a m.actual := by
  constructor
  · intro no i a u
    apply Classical.byContradiction
    intro bad
    refine no.2 ⟨i,a,u,fun w v lw => bad ?_⟩
    have e : w = m.actual := d (point m.actual) rfl w ⟨h.2 i a u w v,lw⟩
    exact e ▸ v
  rintro occup
  exact ⟨l,fun ⟨i,a,u,w⟩ => w _ (occup i a u) l⟩

theorem strong_test (d : DeterminismAt m.actual H L) (h : m.EveryAct H) (l : L m.actual) :
    m.EveryAct L ↔ ∀ i a, m.available i a → ∀ w, m.outcomes i a w → w = m.actual := by
  constructor
  · exact fun k i a u w v => d (point m.actual) rfl w ⟨h.2 i a u w v,k.2 i a u w v⟩
  exact fun k => ⟨l,fun i a u w v => (k i a u w v).symm ▸ l⟩

theorem end_step (d : DeterminismAt m.actual H L) (h : m.EveryAct H)
    (l : m.CounterN L) (p : Region W) (pc : p m.actual) : m.CounterN p :=
  ⟨pc,fun ⟨i,a,u,w⟩ => w _ ((weak_test m H L d h l.1).mp l i a u) pc⟩
inductive History where
  | actual | otherToast | skip
  deriving DecidableEq
open History

def law : Region History := point actual
def toast : Region History := fun x => x ≠ skip
local instance (w : History) : Decidable (toast w) := inferInstanceAs (Decidable (w ≠ skip))
def past : Region History := fun _ => True

-- The first act is always available. Each column lists a compulsory
-- possible outcome and, optionally, a second outcome.
structure Move where
  a : History
  b : History
structure Offer where
  act : Bool → Move
  on : Bool

def menu (s : Offer) : Menu History Unit Bool where
  actual := actual
  slot := ()
  available _ b := b = false ∨ s.on = true
  outcomes _ b w := w = (s.act b).a ∨ w = (s.act b).b
  succeeds _ _ _ := ⟨_,.inl rfl⟩

theorem setup (s : Offer) :
    DeterminismAt actual past law ∧ (menu s).EveryAct past ∧
    law actual ∧ toast actual ∧ (menu s).available () false := by
  exact ⟨fun _ h _ e => (show _ = actual from e.2).symm ▸ h,
    ⟨trivial,fun _ _ _ _ _ => trivial⟩,rfl,by decide,.inl rfl⟩

abbrev Test := Offer → Region History → Prop
def might : Test := fun s p => ¬ (menu s).EveryAct p
def would : Test := fun s p => ¬ (menu s).CounterN p

theorem force (s : Offer) (p : Region History) (h : p actual) :
    would s p ↔ ∃ b, (b = false ∨ s.on = true) ∧ ¬p (s.act b).a ∧ ¬p (s.act b).b := by
  constructor
  · intro f
    apply Classical.byContradiction
    exact fun n => f ⟨h,fun ⟨_,b,u,t⟩ => n ⟨b,u,t _ (.inl rfl),t _ (.inr rfl)⟩⟩
  rintro ⟨b,u,t,v⟩ f
  apply f.2
  exact ⟨(),b,u,fun _ x => by rcases x with rfl|rfl; exact t; exact v⟩

theorem possible (s : Offer) (p : Region History) (h : p actual) :
    might s p ↔ ∃ b, (b = false ∨ s.on = true) ∧ (¬p (s.act b).a ∨ ¬p (s.act b).b) := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro no
    refine f ⟨h,fun _ b u _ k => ?_⟩
    apply Classical.byContradiction
    intro n
    rcases k with rfl | rfl
    · exact no ⟨b,u,.inl n⟩
    exact no ⟨b,u,.inr n⟩
  rintro ⟨b,u,t|v⟩ f
  · exact t (f.2 () b u _ (.inl rfl))
  exact v (f.2 () b u _ (.inr rfl))

def offered (x y : Move) (b : Bool) : Offer := ⟨fun i => if i then y else x,b⟩
def alone (x : History) : Move := ⟨x,x⟩
def locked := offered (alone actual) (alone actual) false
def contingent := offered ⟨actual,otherToast⟩ (alone actual) false
def chance := offered ⟨actual,skip⟩ ⟨skip,actual⟩ true
def different := offered (alone actual) (alone otherToast) true
def luck (b : Bool) := offered (alone actual) (alone skip) b
def alternate := luck true

theorem given_facts :
    would alternate toast ∧ would different law ∧ (menu different).EveryAct toast ∧
    ¬ (menu (luck false)).available () true ∧
    (menu (luck true)).available () true ∧
    (∀ b, (menu chance).outcomes () b actual ∧ (menu chance).outcomes () b skip) := by
  refine ⟨(force alternate toast (by decide : toast actual)).mpr ⟨true,.inr rfl,fun n => n rfl,fun n => n rfl⟩,
    (force different law rfl).mpr ⟨true,.inr rfl,⟨(by intro h; cases h),(by intro h; cases h)⟩⟩,
    ⟨by decide,?_⟩,by simp [menu,luck,offered],.inr rfl,?_⟩
  · intro _ b _ w h
    cases b <;> rcases h with rfl|rfl <;> decide
  intro b
  cases b <;> simp [menu,chance,offered]

theorem first :
    ¬ might locked law ∧ might contingent law ∧ might alternate law ∧
    might chance law ∧ ¬ might different toast ∧ ¬ might (luck false) law ∧ might (luck true) law := by
  simp only [possible _ law rfl,possible _ toast (setup locked).2.2.2.1]
  simp [locked,contingent,
    chance,alternate,different,luck,offered,alone,Bool.exists_bool,law,point,toast]

theorem second :
    ¬ would locked law ∧ ¬ would contingent law ∧ would alternate law ∧
    ¬ would chance law ∧ ¬ would different toast ∧ ¬ would (luck false) law ∧ would (luck true) law := by
  simp only [force _ law rfl,force _ toast (setup locked).2.2.2.1]
  simp [locked,contingent,
    chance,alternate,different,luck,offered,alone,Bool.exists_bool,law,point,toast]
def exclusive := ∀ i a b, m.available i a → m.available i b → ∀ w,
  m.outcomes i a w → m.outcomes i b w → a = b
def apart (i : I) (a b : A) := ∀ w, m.outcomes i a w → ¬ m.outcomes i b w

theorem unique (d : DeterminismAt m.actual H L) (h : m.EveryAct H)
    (k : m.CounterN L) (e : exclusive m) :
    ∀ i a b, m.available i a → m.available i b → a = b := by
  have t := (weak_test m H L d h k.1).mp k
  exact fun i a b u v => e i a b u v _ (t i a u) (t i b v)

theorem recurring :
    exclusive (menu contingent) ∧ (menu contingent).CounterN law ∧ might contingent law ∧
    ¬ exclusive (menu chance) := by
  refine ⟨?_,Classical.byContradiction second.2.1,first.2.1,?_⟩
  · intro i a b u v
    simp [menu,contingent,offered] at u v
    exact fun _ _ _ => u.trans v.symm
  exact fun k => Bool.false_ne_true (k () false true (.inl rfl) (.inr rfl) actual
    (given_facts.2.2.2.2.2 false).1 (given_facts.2.2.2.2.2 true).1)

-- Compare a specified actual performance with another one.
def contrary (i : I) (a : A) (p : Region W) :=
  ∃ b, m.available i b ∧ m.Would i b (neg p) ∧ apart m i a b
def incompatible : Test := fun s p => contrary (menu s) () false p

theorem bound (s : Offer) (p : Region History) :
    incompatible s p → would s p :=
  fun ⟨b,u,h,_⟩ n => n.2 ⟨(),b,u,h⟩

theorem conservative (s : Offer) (p : Region History) (h : p actual)
    (a : (menu s).outcomes () false actual) (e : exclusive (menu s)) :
    incompatible s p ↔ would s p := by
  refine ⟨bound s p,fun yes => ?_⟩
  obtain ⟨b,u,n,k⟩ := (force s p h).mp yes
  have f : (menu s).Would () b (neg p) := by
    rintro w (rfl|rfl)
    · exact n
    exact k
  refine ⟨b,u,f,fun w x y => ?_⟩
  have eq := e () false b (.inl rfl) u _ x y
  subst b
  exact f _ a h

theorem skip_case : incompatible (luck true) law := by
  refine ⟨true,.inr rfl,?_,?_⟩
  · rintro _ (rfl|rfl) k <;> cases k
  intro w p q
  rcases p with rfl|rfl <;> rcases q with h|h <;> cases h

theorem third :
    ¬ incompatible locked law ∧ ¬ incompatible contingent law ∧ incompatible alternate law ∧
    ¬ incompatible chance law ∧ ¬ incompatible different toast ∧
    ¬ incompatible (luck false) law ∧ incompatible (luck true) law := by
  obtain ⟨a,b,_,c,d,e,_⟩ := second
  exact ⟨fun i => a (bound _ _ i),fun i => b (bound _ _ i),skip_case,
    fun i => c (bound _ _ i),fun i => d (bound _ _ i),
    fun i => e (bound _ _ i),skip_case⟩

def nested := offered ⟨actual,skip⟩ (alone skip) true
theorem overlap :
    would nested toast ∧ would nested law ∧ ¬ incompatible nested law ∧
    (menu nested).outcomes () false actual := by
  have t : would nested toast := (force _ _ (setup nested).2.2.2.1).mpr
    ⟨true,.inr rfl,fun n => n rfl,fun n => n rfl⟩
  obtain ⟨d,h,_,pt,_⟩ := setup nested
  refine ⟨t,fun n => t (end_step _ _ _ d h n _ pt),?_,.inl rfl⟩
  rintro ⟨b,_,_,a⟩
  apply a skip (.inr rfl)
  cases b
  · exact .inr rfl
  exact .inl rfl
theorem distinction (d : DeterminismAt m.actual H L) (h : m.EveryAct H)
    (i : I) (a : A) (actualRun : m.outcomes i a m.actual) :
    contrary m i a L ↔ ∃ b, m.available i b ∧ apart m i a b := by
  constructor
  · exact fun ⟨b,u,_,c⟩ => ⟨b,u,c⟩
  rintro ⟨b,u,c⟩
  refine ⟨b,u,fun w k l => ?_,c⟩
  have e : w = m.actual := d (point m.actual) rfl w ⟨h.2 i b u w k,l⟩
  exact c w (e.symm ▸ actualRun) k

theorem given_does_not_settle :
    ∃ s, s.on = true ∧ (menu s).available () true ∧
      ¬ would s law ∧ ¬ would s toast ∧ might s law := by
  refine ⟨chance,rfl,.inr rfl,second.2.2.2.1,?_,first.2.2.2.1⟩
  exact fun n => n ⟨(setup chance).2.2.2.1,
    fun ⟨_,b,_,f⟩ => f actual (given_facts.2.2.2.2.2 b).1 (setup chance).2.2.2.1⟩
-- Relabel the actual and skip outcomes as silence and telling.
-- Exact performances are disjoint, while strategies may allow both.
theorem performance :
    exclusive (menu alternate) ∧
    (∀ b w, (menu alternate).outcomes () b w ↔ w = if b then skip else actual) ∧
    (∀ b, ¬ (menu chance).Would () b toast ∧ ¬ (menu chance).Would () b (neg toast)) ∧
    (menu alternate).Would () false toast ∧ (menu alternate).Would () true (neg toast) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i a b _ _ w k v
    cases a <;> cases b <;> simp_all [menu,alternate,luck,offered,alone]
  · intro b w
    cases b <;> simp [menu,alternate,luck,offered,alone]
  · intro b
    obtain ⟨u,v⟩ := given_facts.2.2.2.2.2 b
    exact ⟨fun h => h _ v rfl,fun h => h _ u (by decide)⟩
  · rintro _ (rfl|rfl) <;> decide
  rintro _ (rfl|rfl) <;> exact fun h => h rfl
end Comparison

end Philosophy.Arguments.ConsequenceArgument
end
