module

public import Philosophy.Arguments.Implicature.Reconstruction

/-!
# Grice — Conversational implicature

When does a truthful regional reply establish that the speaker cannot warrant greater
precision, and when might it reveal reluctance?
-/

@[expose] public section
namespace Philosophy.Arguments.Implicature

namespace Comparison
open Reconstruction

abbrev Place := Bool × Bool
abbrev State := Claim Place
def Named (e : State) := ∃ x, K e (fun y => y = x)
def Fixed (e : State) (f : Place → Bool) := ∃ b, K e (fun y => f y = b)
def Advice (e : State) := Fixed e Prod.fst
def Road (e : State) := Fixed e Prod.snd
def region : State := fun _ => True
def near : State := fun x => x.1 = true
def east : State := fun x => x.2 = true
def address : State := fun x => x = (true,true)

structure Context where
  visit : Bool := true
  directory : Bool := false
  signal : Bool := false
  enabled : Bool := true
def trip : Context := {}
def clue : Context := {directory := true}
def shortCode : Context := {signal := true}
def country : Context := {visit := false}
def broken : Context := {enabled := false}

inductive Reading where | literal | finalOnly | helpful deriving DecidableEq
open Reading
def need (c : Context) := c.visit = true ∧ c.signal = false
def due (m : Reading) (c : Context) (e : State) :=
  (need c ∧ (if m = literal then Named e else Advice e)) ∨
  (c.directory = true ∧ m ≠ finalOnly ∧ Road e)
def Reply (m : Reading) (c : Context) (willing : Prop) (e : State) :=
  (∃ x, e x) ∧ K e region ∧ (c.signal = true → K e near) ∧
  (willing → c.enabled = true → ¬ due m c e)
def Withhold (m : Reading) (c : Context) (fact : State → Prop) :=
  ∀ e, Reply m c True e → ¬ fact e
def Reluctant (m : Reading) (c : Context) :=
  ∀ w e, Named e → Reply m c w e → ¬ w

theorem reversal (m : Reading) (c : Context) : Reluctant m c ↔ Withhold m c Named := by
  constructor
  · exact fun h e r n => h True e n r trivial
  · rintro h w e n ⟨p,q,t,u⟩ hw
    exact h e ⟨p,q,t,fun _ => u hw⟩ n

theorem located (e : State) (n : Named e) : Advice e ∧ Road e := by
  obtain ⟨x,k⟩ := n
  exact ⟨⟨x.1,fun _ h => congrArg Prod.fst (k _ h)⟩,
    ⟨x.2,fun _ h => congrArg Prod.snd (k _ h)⟩⟩

theorem whole : ¬ Advice region ∧ ¬ Road region := by
  constructor
  · rintro ⟨_,h⟩
    exact Bool.noConfusion ((h (true,false) trivial).trans (h (false,false) trivial).symm)
  · rintro ⟨_,h⟩
    exact Bool.noConfusion ((h (false,true) trivial).trans (h (false,false) trivial).symm)

theorem supported (m : Reading) (c : Context) (s : c.signal = false) :
    Reply m c True region := by
  refine ⟨⟨(true,true),trivial⟩,fun _ _ => trivial,fun h => False.elim (Bool.noConfusion (h.symm.trans s)),?_⟩
  rintro _ _ (⟨_,k⟩|⟨_,_,k⟩)
  · split at k
    · exact whole.1 (located _ k).1
    · exact whole.1 k
  · exact whole.2 k

theorem known_address : Named address ∧ K address near :=
  ⟨⟨(true,true),fun _ h => h⟩,fun _ h => congrArg Prod.fst h⟩

theorem compatible (m : Reading) (c : Context) :
    Reply m c False address ∧
    ((¬ need c ∧ c.directory = false) ∨ c.enabled = false → Reply m c True address) := by
  have yes : ∃ x, address x := ⟨(true,true),rfl⟩
  refine ⟨⟨yes,fun _ _ => trivial,fun _ => known_address.2,fun w => w.elim⟩,
    fun a => ⟨yes,fun _ _ => trivial,fun _ => known_address.2,?_⟩⟩
  rintro _ e h
  rcases a with ⟨n,d⟩|u
  · exact h.elim (fun k => n k.1) (fun k => Bool.noConfusion (k.1.symm.trans d))
  · exact Bool.noConfusion (e.symm.trans u)

theorem town (m : Reading) : Withhold m trip Named := by
  intro e r n
  apply r.2.2.2 trivial rfl
  left
  refine ⟨⟨rfl,rfl⟩,?_⟩
  split
  · exact n
  · exact (located _ n).1

theorem exceptions (m : Reading) :
    ¬ Withhold m country Named ∧ ¬ Withhold m shortCode Named ∧
    ¬ Withhold m broken Named := by
  exact ⟨fun h => h address ((compatible _ _).2 (.inl ⟨by simp [need,country],rfl⟩)) known_address.1,
    fun h => h address ((compatible _ _).2 (.inl ⟨by simp [need,shortCode],rfl⟩)) known_address.1,
    fun h => h address ((compatible _ _).2 (.inr rfl)) known_address.1⟩

theorem motive (m : Reading) : Reluctant m trip ∧ ¬ Reluctant m broken :=
  ⟨(reversal _ _).mpr (town m),fun h => (exceptions m).2.2 ((reversal _ _).mp h)⟩

theorem partial_info : Advice near ∧ ¬ Road near ∧ Road east ∧ ¬ Advice east := by
  refine ⟨⟨true,fun _ h => h⟩,?_,⟨true,fun _ h => h⟩,?_⟩
  · rintro ⟨_,h⟩
    exact Bool.noConfusion ((h (true,true) rfl).trans (h (true,false) rfl).symm)
  · rintro ⟨_,h⟩
    exact Bool.noConfusion ((h (true,true) rfl).trans (h (false,true) rfl).symm)

theorem advice (m : Reading) : Withhold m trip Advice ↔ m ≠ literal := by
  constructor
  · rintro h rfl
    refine h near ?_ partial_info.1
    refine ⟨⟨(true,true),rfl⟩,fun _ _ => trivial,fun _ _ h => h,?_⟩
    rintro _ _ (⟨_,n⟩|⟨u,_,_⟩)
    · exact partial_info.2.1 (located near n).2
    · cases u
  · intro a e r k
    exact r.2.2.2 trivial rfl (.inl ⟨⟨rfl,rfl⟩,by simpa [a] using k⟩)

theorem road (m : Reading) (c : Context) (wire : c.enabled = true) (s : c.signal = false) :
    Withhold m c Road ↔ c.directory = true ∧ m ≠ finalOnly := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    refine h east ?_ partial_info.2.2.1
    refine ⟨⟨(true,true),rfl⟩,fun _ _ => trivial,
      fun v => False.elim (Bool.noConfusion (v.symm.trans s)),?_⟩
    rintro _ _ (⟨_,k⟩|⟨u,v,_⟩)
    · split at k
      · exact partial_info.2.2.2 (located east k).1
      · exact partial_info.2.2.2 k
    · exact no ⟨u,v⟩
  · exact fun a _ r k => r.2.2.2 trivial wire (.inr ⟨a.1,a.2,k⟩)

theorem choices : ¬ Withhold literal trip Advice ∧ Withhold finalOnly trip Advice ∧
    Withhold helpful trip Advice ∧ Withhold literal clue Road ∧
    ¬ Withhold finalOnly clue Road ∧ Withhold helpful clue Road ∧
    ∀ m, ¬ Withhold m trip Road := by
  exact ⟨fun h => (advice _).mp h rfl,(advice _).mpr (by decide),(advice _).mpr (by decide),
    (road _ _ rfl rfl).mpr ⟨rfl,by decide⟩,fun h => ((road _ _ rfl rfl).mp h).2 rfl,
    (road _ _ rfl rfl).mpr ⟨rfl,by decide⟩,fun m h => Bool.noConfusion ((road m trip rfl rfl).mp h).1⟩

def menu (c : Context) : Menu Place := fun p =>
  (need c ∧ ∃ x, p = (fun y => y = x)) ∨
    (c.directory = true ∧ ∃ b, p = (fun y => y.2 = b))

theorem literal_check (c : Context) (e : State) :
    Answer (menu c) region e ↔ ¬ due literal c e := by
  constructor
  · rintro a (⟨n,k⟩|⟨d,_,b,k⟩)
    · have named : Named e := k
      obtain ⟨x,t⟩ := named
      have neq : (!x.1,x.2) ≠ x := by cases x with | mk w v => cases w <;> simp
      exact neq (a.2 _ (.inl ⟨n,x,rfl⟩) t (fun _ _ => trivial) _ trivial)
    · have neq : (!b) ≠ b := by cases b <;> decide
      exact neq (a.2 _ (.inr ⟨d,b,rfl⟩) k (fun _ _ => trivial) (false,!b) trivial)
  · intro no
    refine ⟨fun _ _ => trivial,?_⟩
    rintro _ (⟨n,x,rfl⟩|⟨d,b,rfl⟩) h _
    · exact (no (.inl ⟨n,show Named e from ⟨x,h⟩⟩)).elim
    · exact (no (.inr ⟨d,by decide,b,h⟩)).elim

-- The earlier town space is already restricted to the literal region.
-- Lift back to a second region to check what would entail that report.
def south (p : Bool × Place) := p.1 = true
def farAdvice (b : Bool) (p : Bool × Place) := p.2.1 = b

theorem outside (b : Bool) :
    ¬ Entails (farAdvice b) south ∧ ¬ Entails south (farAdvice b) :=
  ⟨fun h => Bool.noConfusion (h (false,b,false) rfl),
    fun h => (show (!b) ≠ b by cases b <;> decide) (h (true,!b,false) rfl)⟩

theorem combined (e : State) :
    due helpful clue e ↔ due finalOnly clue e ∨ due literal clue e := by
  simp [due,need,clue]
  have h : Named e → Advice e := fun n => (located _ n).1
  grind

-- A road response must preserve an already communicated positive decision.
abbrev Code := Bool → Prop
def priority (c : Context) (code : Code) (e : State) :=
  (need c ∧ Advice e) ∨
    (c.directory = true ∧ ∃ b, K e (fun x => x.2 = b) ∧ (c.signal = true → code b))
def offer (c : Context) (code : Code) (w : Prop) (e : State) :=
  (∃ x, e x) ∧ K e region ∧ (c.signal = true → K e near) ∧
  (w → c.enabled = true → ¬ priority c code e)
def ruleOut (c : Context) (code : Code) (p : State → Prop) :=
  ∀ e, offer c code True e → ¬ p e
def reserve (c : Context) (code : Code) (p : State → Prop) :=
  ∀ w e, p e → offer c code w e → ¬ w

theorem new_reverse (c : Context) (code : Code) (p : State → Prop) :
    reserve c code p ↔ ruleOut c code p := by
  constructor
  · exact fun h e r n => h True e n r trivial
  · rintro h w e n ⟨a,b,d,u⟩ hw
    exact h e ⟨a,b,d,fun _ => u hw⟩ n

theorem preserve (c : Context) (code : Code)
    (pair : c.directory = true → c.signal = true → ∀ b, code b) (w : Prop) (e : State) :
    offer c code w e ↔ Reply helpful c w e := by
  have iff : priority c code e ↔ due helpful c e := by
    constructor
    · rintro (⟨n,a⟩|⟨d,b,h,_⟩)
      · exact .inl ⟨n,a⟩
      · exact .inr ⟨d,by decide,b,h⟩
    · rintro (⟨n,a⟩|⟨d,_,b,h⟩)
      · exact .inl ⟨n,a⟩
      · exact .inr ⟨d,b,h,fun s => pair d s b⟩
  unfold offer Reply
  rw [iff]

def paired : Context := {signal := true,directory := true}
def KnowsRoad (b : Bool) (e : State) := K e (fun x => x.2 = b)
def onRoad (b : Bool) : State := fun x => x = (true,b)

theorem exact_code (code : Code) (b : Bool) :
    ruleOut paired code (KnowsRoad b) ↔ code b := by
  constructor
  · intro r
    apply Classical.byContradiction
    intro no
    refine r (onRoad b) ⟨⟨_,rfl⟩,fun _ _ => trivial,fun _ _ h => congrArg Prod.fst h,?_⟩
      (fun _ h => congrArg Prod.snd h)
    rintro _ _ (⟨n,_⟩|⟨_,d,k,a⟩)
    · cases n.2
    · have eq : b = d := k _ rfl
      exact no (eq.symm ▸ a rfl)
  · exact fun y _ r k => r.2.2.2 trivial rfl (.inr ⟨rfl,b,k,fun _ => y⟩)

theorem menus (code : Code) :
    (ruleOut paired code Road ↔ ∀ b, code b) ∧
    (reserve paired code Named ↔ ∀ b, code b) ∧
    (∀ b, reserve paired code (KnowsRoad b) ↔ code b) := by
  have roadAll : ruleOut paired code Road ↔ ∀ b, code b := by
    constructor
    · exact fun h b => (exact_code _ _).mp (fun e o k => h e o ⟨b,k⟩)
    · rintro h e o ⟨b,k⟩
      exact (exact_code _ b).mpr (h b) e o k
  refine ⟨roadAll,?_,fun b => (new_reverse _ _ _).trans (exact_code code b)⟩
  rw [new_reverse]
  constructor
  · intro h b
    apply (exact_code code b).mp
    intro e o k
    exact h e o ⟨(true,b),fun x p => Prod.ext (o.2.2.1 rfl x p) (k x p)⟩
  · exact fun h e o n => roadAll.mpr h e o (located e n).2

theorem code_cases :
    ¬ ruleOut paired (fun _ => False) Road ∧
    reserve paired (fun b => b = true) (KnowsRoad true) ∧
    ¬ reserve paired (fun b => b = true) Named ∧
    ruleOut paired (fun _ => True) Road ∧ reserve paired (fun _ => True) Named := by
  exact ⟨fun h => (menus _).1.mp h true,((menus _).2.2 _).mpr rfl,
    fun h => Bool.noConfusion ((menus _).2.1.mp h false),
    (menus _).1.mpr (fun _ => trivial),(menus _).2.1.mpr (fun _ => trivial)⟩

theorem recheck (code : Code) :
    ruleOut trip code Named ∧ ruleOut trip code Advice ∧
    ¬ ruleOut country code Named ∧ ruleOut clue code Road ∧
    ¬ ruleOut trip code Road ∧ ¬ ruleOut shortCode code Named ∧
    ¬ ruleOut broken code Named ∧ reserve trip code Named ∧ ¬ reserve broken code Named := by
  have f (c : Context) (h : ¬(c.directory = true ∧ c.signal = true)) (p : State → Prop) :
      ruleOut c code p ↔ Withhold helpful c p := by
    simp only [ruleOut,Withhold,preserve c code (fun d s => (h ⟨d,s⟩).elim)]
  have t := f trip (by simp [trip])
  have a := f country (by simp [country])
  have b := f broken (by simp [broken])
  have d := f clue (by simp [clue])
  have s := f shortCode (by simp [shortCode])
  rw [new_reverse,new_reverse,t,t,a,d,t,s,b]
  have u := choices.2.2
  have v := exceptions helpful
  exact ⟨town _,u.1,v.1,u.2.2.2.1,u.2.2.2.2 _,v.2.1,v.2.2,town _,v.2.2⟩

theorem working_signal (code : Code) : offer paired code True near ∧
    (∀ b, offer paired code False (onRoad b)) ∧
    (∀ b, ¬ code b → offer paired code True (onRoad b)) := by
  refine ⟨⟨⟨(true,true),rfl⟩,fun _ _ => trivial,fun _ _ h => h,?_⟩,
    fun b => ⟨⟨_,rfl⟩,fun _ _ => trivial,fun _ _ h => congrArg Prod.fst h,fun w => w.elim⟩,?_⟩
  · rintro _ _ (⟨n,_⟩|⟨_,a,k,_⟩)
    · cases n.2
    · exact partial_info.2.1 ⟨a,k⟩
  · intro b n
    refine ⟨⟨_,rfl⟩,fun _ _ => trivial,fun _ _ h => congrArg Prod.fst h,?_⟩
    rintro _ _ (⟨a,_⟩|⟨_,d,k,p⟩)
    · cases a.2
    · have e : b = d := k _ rfl
      exact n (e.symm ▸ p rfl)

end Comparison

end Philosophy.Arguments.Implicature
end
