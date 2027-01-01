module

public import Philosophy.Arguments.Dream.Reconstruction

/-!
# Descartes — The dream argument

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Dream

/-!
## Alternative premises

Which newly attended possibility defeats the fireside attribution?
-/

namespace Alternatives
open Reconstruction
variable {W E : Type} {r : W → W → Prop} {b : E → Prop}
  {o : W → E} {p : W → Prop} {w : W}
def attend (r : W → W → Prop) (x : W) := fun a v => r a v ∨ v = x

theorem update (known : Knows o r b p w) (x : W) :
    Knows o (attend r x) b p w ↔ (o x = o w → p x) := by
  constructor
  · exact fun k e => k.2.2 x ⟨Or.inr rfl,e⟩
  · intro h
    refine ⟨known.1,known.2.1,?_⟩
    rintro v ⟨old | rfl,e⟩
    · exact known.2.2 v ⟨old,e⟩
    · exact h e

theorem defeat (known : Knows o r b p w) (x : W) :
    ¬ Knows o (attend r x) b p w ↔ o x = o w ∧ ¬ p x := by
  rw [update known]
  exact not_imp

open Situation
def wakingPair (_ v : Situation) := v = hearth ∨ v = otherHearth

theorem initial : Knows appearance wakingPair seesFire byFire hearth := by
  refine ⟨rfl,trivial,?_⟩
  rintro v ⟨rfl | rfl,_⟩ <;> trivial

theorem trials :
    ¬ wakingPair hearth readingInBed ∧ ¬ wakingPair hearth sleeping ∧
    Knows appearance (attend wakingPair readingInBed) seesFire byFire hearth ∧
    ¬ Knows appearance (attend wakingPair sleeping) seesFire byFire hearth := by
  refine ⟨by simp [wakingPair], by simp [wakingPair], (update initial _).mpr ?_,
      (defeat initial _).mpr ⟨rfl,id⟩⟩
  intro e
  cases e

theorem reconstruction {s : W → W → Prop} (kr : Knows o r b p w)
    (ks : Knows o s b p w) (x : W) :
    Knows o (attend r x) b p w ↔ Knows o (attend s x) b p w :=
  (update kr x).trans (update ks x).symm
end Alternatives

/-!
## Boundary case

Does a matching dream at each finite depth imply a single dream matching the whole record?
-/

namespace Boundary
open Reconstruction

inductive W where | awake | dozing | limited (depth : Nat) | counterfeit
open W

def fire : W → Prop
  | awake | dozing => True
  | _ => False

def sleeping (w : W) := w ≠ awake

/- At depth zero all report the same immediate experience. A limited
dream loses apparent coherence after its own cutoff. -/
def check (perfect : Bool) (w : W) (i : Nat) : Bool :=
  match w with
  | awake | dozing => true
  | limited k => decide (i ≤ k)
  | counterfeit => perfect || decide (i = 0)

def prefixAt (perfect : Bool) (n : Nat) (w : W) (i : Fin (n+1)) :=
  check perfect w i.val

theorem finite_match (p : Bool) (n : Nat) :
    ErrorDream (prefixAt p n) sleeping fire awake := by
  refine ⟨fun h => h rfl,True.intro,limited n,(fun h => by cases h),?_,id⟩
  funext i
  change decide (i.val ≤ n) = true
  exact decide_eq_true (by omega)

theorem finite_defeat (p : Bool) (n : Nat) (belief : (Fin (n+1) → Bool) → Prop) :
    ¬ Knows (prefixAt p n) AllCases belief fire awake ∧
    ¬ Knows (prefixAt p n) AllCases belief (fun v => ¬ sleeping v) awake :=
  dream_defeat (finite_match p n) belief

theorem complete :
    Knows (check false) AllCases (fun _ => True) fire awake := by
  refine ⟨True.intro,True.intro,?_⟩
  rintro v ⟨_,same⟩
  cases v with
  | awake | dozing => trivial
  | limited k =>
    have e : decide (k+1 ≤ k) = true := congrFun same (k+1)
    have := of_decide_eq_true e
    omega
  | counterfeit => exact Bool.noConfusion (congrFun same 1)

theorem permanent : ErrorDream (check true) sleeping fire awake :=
  ⟨fun h => h rfl,True.intro,counterfeit,(fun h => by cases h),rfl,id⟩

/- Independent confirmation of a past location. In the shortest dream
the subject was recently at the hearth and is now elsewhere. -/
def pastHere : W → Bool
  | awake | dozing | limited 0 => true
  | _ => false

def enriched (p : Bool) (n : Nat) (w : W) := (prefixAt p n w, pastHere w)

theorem alone (p : Bool) :
    ErrorDream (enriched p 0) sleeping fire awake := by
  refine ⟨fun h => h rfl,True.intro,limited 0,(fun h => by cases h),?_,id⟩
  refine Prod.ext ?_ rfl
  funext i
  change decide (i.val ≤ 0) = true
  exact decide_eq_true (by omega)

theorem authenticated (p : Bool) (n : Nat) :
    (Knows (enriched p n) AllCases (fun _ => True) fire awake ↔ 0 < n) ∧
    ¬ Knows (enriched p n) AllCases (fun _ => True) (fun v => ¬ sleeping v) awake := by
  refine ⟨⟨?_,?_⟩,fun h => h.2.2 dozing ⟨trivial,rfl⟩ (fun e => by cases e)⟩
  · intro h
    cases n with
    | zero => exact ((dream_defeat (alone p) _).1 h).elim
    | succ n => omega
  · intro positive
    refine ⟨True.intro,True.intro,?_⟩
    rintro v ⟨_,same⟩
    have tag : pastHere v = true := congrArg Prod.snd same
    cases v with
    | awake | dozing => trivial
    | counterfeit => cases tag
    | limited k =>
      cases k with
      | succ k => cases tag
      | zero =>
        exact Bool.noConfusion (congrFun (congrArg Prod.fst same) ⟨1,by omega⟩)

theorem no_extraction :
    (∀ n, ErrorDream (prefixAt false n) sleeping fire awake) ∧
    ¬ ErrorDream (check false) sleeping fire awake ∧
    ¬ Knows (check true) AllCases (fun _ => True) fire awake :=
  ⟨finite_match false,fun h => (dream_defeat h _).1 complete,
    (dream_defeat permanent _).1⟩

end Boundary

/-!
## Related arguments

Does Moore’s inability to exhibit his evidence of waking give the meditator a matching dream
that defeats knowledge?
-/

namespace Exchange
open Reconstruction
variable {W E C V : Type}

def report (obs : W → E) (showing : C → E → V) (i : C) := showing i ∘ obs

def CanShow (obs : W → E) (showing : C → E → V) (w : W) (p : W → Prop) :=
  ∃ i, Settled (report obs showing i) AllCases p w

def Together (obs : W → E) (showing : C → E → V) (w : W) :=
  ∀ i j, ∃ k, ∀ x, report obs showing k x = report obs showing k w →
    report obs showing i x = report obs showing i w ∧
    report obs showing j x = report obs showing j w

def silence (obs : W → E) (showing : C → E → V) (w v : W) :=
  ∀ i, report obs showing i v = report obs showing i w

theorem to_private {obs : W → E} {showing : C → E → V} {w : W} {p : W → Prop}
    (exhibit : CanShow obs showing w p) :
    Settled obs AllCases p w := by
  obtain ⟨i,h⟩ := exhibit
  exact fun v e => h v ⟨trivial,congrArg (showing i) e.2⟩

theorem finite_case (obs : W → E) (showing : C → E → V) (w : W) (p : W → Prop)
    (start : C) (join : Together obs showing w) (errors : List W)
    (all : ∀ v, ¬ p v → v ∈ errors) :
    ¬ CanShow obs showing w p ↔ ∃ v, ¬ p v ∧ silence obs showing w v := by
  constructor
  · intro failure
    apply Classical.byContradiction
    intro none
    have pack (xs : List W) : ∃ i, ∀ v ∈ xs,
        report obs showing i v = report obs showing i w → p v := by
      induction xs with
      | nil => exact ⟨start,by simp⟩
      | cons x xs ih =>
        obtain ⟨i,rest⟩ := ih
        have one : ∃ j, report obs showing j x = report obs showing j w → p x := by
          apply Classical.byContradiction
          intro no
          exact none ⟨x,fun h => no ⟨start,fun _ => h⟩,
            fun j => Classical.byContradiction (fun ne => no ⟨j,fun e => (ne e).elim⟩)⟩
        obtain ⟨j,h⟩ := one
        obtain ⟨k,split⟩ := join i j
        refine ⟨k,?_⟩
        intro v mem eq
        rcases List.mem_cons.mp mem with rfl|m
        · exact h (split _ eq).2
        exact rest v m (split v eq).1
    obtain ⟨i,clear⟩ := pack errors
    exact failure ⟨i,fun v e => Classical.byContradiction (fun no => no (clear v (all v no) e.2))⟩
  rintro ⟨v,no,allSame⟩ ⟨i,h⟩
  exact no (h v ⟨trivial,allSame i⟩)

theorem skeptic (obs : W → E) (showing : C → E → V) (w : W) (dream p : W → Prop)
    (here : p w) (awake : ¬ dream w) (start : C) (join : Together obs showing w)
    (sleepers : List W) (all : ∀ v, dream v → v ∈ sleepers)
    (giveAll : ∀ v, dream v → silence obs showing w v → obs v = obs w)
    (away : ∀ v, dream v → obs v = obs w → ¬ p v)
    (refusal : ¬ CanShow obs showing w (fun v => ¬ dream v)) :
    ErrorDream obs dream p w ∧
    ∀ b, ¬ Knows obs AllCases b p w ∧ ¬ Knows obs AllCases b (fun v => ¬ dream v) w := by
  obtain ⟨v,no,h⟩ := (finite_case obs showing w _ start join sleepers
    (fun v notNot => all v (Classical.byContradiction notNot))).mp refusal
  have asleep := Classical.byContradiction no
  have full := giveAll v asleep h
  have error : ErrorDream obs dream p w := ⟨awake,here,v,asleep,full,away v asleep full⟩
  exact ⟨error,dream_defeat error⟩

inductive Stage where
  | display | second | misplaced | empty | aimless | prop | resting
  deriving DecidableEq
open Stage

def dream : Stage → Prop
  | misplaced | empty | resting => True
  | _ => False
def awake : Stage → Prop := fun x => ¬ dream x
def place (x : Stage) := x = display ∨ x = second ∨ x = resting
def two (x : Stage) := place x ∨ x = misplaced ∨ x = aimless

abbrev Signs := Bool × Bool × Bool
def signs : Stage → Signs
  | display => (true,true,true)
  | second => (true,true,false)
  | misplaced => (true,false,true)
  | empty => (false,true,true)
  | aimless | resting => (false,false,false)
  | prop => (false,false,true)
def single : Bool → Signs → Bool
  | true => Prod.fst
  | false => fun s => s.2.1
def both (_ : Unit) (s : Signs) := (s.1,s.2.1)
def full (_ : Unit) (s : Signs) := s
def yes {X : Type} (_ : X) := True

theorem split :
    ¬ CanShow signs single display awake ∧
    (∀ x, dream x → ¬ silence signs single display x) ∧
    ¬ Together signs single display := by
  have no : ¬ CanShow signs single display awake := by
    rintro ⟨i,h⟩
    cases i
    · exact h empty ⟨trivial,rfl⟩ trivial
    exact h misplaced ⟨trivial,rfl⟩ trivial
  have found (x) (d : dream x) (h : silence signs single display x) : False := by
    have a := h true
    have b := h false
    cases x <;> simp_all [dream,report,single,signs]
  refine ⟨no,found,?_⟩
  intro join
  have all : ∀ x, ¬ awake x → x ∈ [misplaced,empty,resting] := by
    intro x
    cases x <;> simp [awake,dream]
  obtain ⟨v,neg,h⟩ := (finite_case _ _ _ _ true join _ all).mp no
  exact neg (fun d => found v d h)

def complete (obs : W → E) (showing : C → E → V) (w : W) :=
  CanShow obs showing w (fun v => obs v = obs w)

theorem disclose {obs : W → E} {showing : C → E → V} {w : W} (tell : complete obs showing w)
    (p : W → Prop) (known : Settled obs AllCases p w) : CanShow obs showing w p := by
  obtain ⟨i,h⟩ := tell
  exact ⟨i,fun v k => known v ⟨trivial,h v k⟩⟩

theorem redundant :
    CanShow signs both display awake ∧ CanShow signs both display place ∧
    ¬ complete signs both display ∧ complete signs full display ∧
    ¬ Discriminable signs dream ∧ Knows signs AllCases yes awake display := by
  have bothSet : CanShow signs both display (fun v => awake v ∧ place v) := by
    refine ⟨(),?_⟩
    rintro v ⟨_,e⟩
    cases v <;> simp_all [report,both,signs,awake,dream,place]
  obtain ⟨i,h⟩ := bothSet
  have bySign : CanShow signs both display awake := ⟨i,fun v e => (h v e).1⟩
  refine ⟨bySign,⟨i,fun v e => (h v e).2⟩,?_,⟨(),fun _ h => h.2⟩,?_,
    trivial,⟨(by simp [awake,dream]),to_private bySign⟩⟩
  · rintro ⟨_,proof⟩
    have eq := proof second ⟨trivial,rfl⟩
    cases eq
  intro disc
  exact (show ¬ dream aimless by intro h;cases h)
    (test_criterion.mp disc resting trivial aimless ⟨trivial,rfl⟩)

def alter (who : Stage) (v : Stage) := if v = who then signs display else signs v

/-- The step used from 061, restricted to the local proof from the
indicated locations to the existence of two hands. -/
def proof (obs : Stage → Signs) :=
  (∃ v, two v ∧ ¬ place v) ∧ Knows obs AllCases yes place display ∧
    ∀ v, place v → two v

theorem speaker (obs : Stage → Signs) :
    proof obs → Knows obs AllCases yes two display := by
  rintro ⟨_,⟨_,h,settled⟩,step⟩
  exact ⟨trivial,step display h,closure settled step⟩

theorem unshown :
    proof signs ∧ Knows signs AllCases yes two display ∧
    Knows signs AllCases yes awake display ∧ ¬ CanShow signs single display place ∧
    ¬ CanShow signs single display awake := by
  have pr : proof signs := ⟨⟨misplaced,.inr (.inl rfl),by simp [place]⟩,
    ⟨trivial,.inl rfl,to_private redundant.2.1⟩,fun _ h => .inl h⟩
  refine ⟨pr,speaker _ pr,redundant.2.2.2.2.2,?_,split.1⟩
  rintro ⟨i,h⟩
  cases i
  · exact (show ¬ place empty by simp [place]) (h _ ⟨trivial,rfl⟩)
  exact (show ¬ place misplaced by simp [place]) (h _ ⟨trivial,rfl⟩)

theorem misplaced_hands :
    ErrorDream (alter misplaced) dream place display ∧
    ¬ proof (alter misplaced) ∧
    ¬ Knows (alter misplaced) AllCases yes awake display ∧
    Knows (alter misplaced) AllCases yes two display := by
  have error : ErrorDream (alter misplaced) dream place display :=
    ⟨by simp [dream],.inl rfl,misplaced,trivial,rfl,by simp [place]⟩
  have d := dream_defeat error yes
  refine ⟨error,fun h => d.1 h.2.1,d.2,trivial,.inl (.inl rfl),?_⟩
  rintro v ⟨_,eq⟩
  cases v <;> simp_all [two,place,alter,signs]

theorem lost_hands :
    ErrorDream (alter empty) dream two display ∧ ¬ proof (alter empty) ∧
    ¬ Knows (alter empty) AllCases yes two display := by
  have err : ErrorDream (alter empty) dream two display :=
    ⟨by simp [dream],.inl (.inl rfl),empty,trivial,rfl,by simp [two,place]⟩
  have fail := (dream_defeat err yes).1
  exact ⟨err,fun h => fail (speaker _ h),fail⟩

theorem resting_hands :
    proof (alter resting) ∧
    ¬ Knows (alter resting) AllCases yes awake display ∧
    CanShow (alter resting) full display place ∧
    ¬ CanShow (alter resting) full display awake := by
  have h : CanShow (alter resting) full display place := by
    refine ⟨(),?_⟩
    rintro v ⟨_,eq⟩
    cases v <;> simp_all [report,full,alter,signs,place]
  have no : ¬ Settled (alter resting) AllCases awake display :=
    fun s => s resting ⟨trivial,rfl⟩ trivial
  exact ⟨⟨⟨misplaced,.inr (.inl rfl),by simp [place]⟩,⟨trivial,.inl rfl,to_private h⟩,
    fun _ x => .inl x⟩,fun k => no k.2.2,h,fun e => no (to_private e)⟩

def inspect (x : Stage) := decide (x ≠ prop)
def genuineCheck (x : Stage) := x ≠ prop

theorem inspection :
    Knows inspect AllCases yes genuineCheck display ∧
    ¬ Knows inspect AllCases yes awake display ∧
    ¬ Knows inspect AllCases yes two display ∧
    Knows (alter prop) AllCases yes awake display ∧
    ¬ Knows (alter prop) AllCases yes place display := by
  have n : ¬ place prop := by simp [place]
  refine ⟨⟨trivial,by simp [genuineCheck],?_⟩,fun h => h.2.2 empty ⟨trivial,rfl⟩ trivial,
    fun h => (show ¬ two empty by simp [two,place]) (h.2.2 _ ⟨trivial,rfl⟩),
    ⟨trivial,by simp [awake,dream],?_⟩,fun h => n (h.2.2 _ ⟨trivial,rfl⟩)⟩
  · rintro v ⟨_,eq⟩ bad
    subst v
    cases eq
  rintro v ⟨_,eq⟩
  cases v <;> simp_all [alter,signs,awake,dream]

namespace Hearth
open Reconstruction.Situation

def privateObs (fake : Bool) (x : Situation) := (appearance x,linked fake x)
def visible (_ : Unit) (x : Bool × Bool) := x.1
def affirmative (x : Bool × Bool) := seesFire x.1

theorem fireside (fake : Bool) :
    ¬ CanShow (privateObs fake) visible hearth (fun v => ¬ Situation.dream v) ∧
    ¬ CanShow (privateObs fake) visible hearth byFire ∧
    (Knows (privateObs fake) AllCases affirmative byFire hearth ↔ fake = false) ∧
    (Knows (privateObs fake) AllCases affirmative (fun v => ¬ Situation.dream v) hearth ↔
      fake = false) := by
  refine ⟨?_,?_,memory_test fake,?_⟩
  · rintro ⟨_,h⟩
    exact h sleeping ⟨trivial,rfl⟩ trivial
  · rintro ⟨_,h⟩
    exact h sleeping ⟨trivial,rfl⟩
  cases fake
  · refine ⟨fun _ => rfl,fun _ => ⟨rfl,id,?_⟩⟩
    rintro v ⟨_,h⟩
    cases v <;> simp_all [privateObs,linked,Situation.dream]
  constructor
  · intro k
    exact False.elim (k.2.2 sleeping ⟨trivial,rfl⟩ trivial)
  intro h
  cases h

theorem refusal :
    Together (privateObs false) visible hearth ∧
    silence (privateObs false) visible hearth sleeping ∧
    privateObs false sleeping ≠ privateObs false hearth ∧
    ∀ b, ¬ Knows (privateObs true) AllCases b byFire hearth ∧
      ¬ Knows (privateObs true) AllCases b (fun v => ¬ Situation.dream v) hearth :=
  ⟨fun _ _ => ⟨(),fun _ e => ⟨e,e⟩⟩,fun _ => rfl,by simp [privateObs,linked],
    dream_defeat (dream := Situation.dream) ⟨id,trivial,sleeping,trivial,rfl,id⟩⟩
end Hearth

def present : Stage → Bool → Prop
  | display | second | resting | misplaced | aimless => fun _ => True
  | prop => fun hand => hand = false
  | empty => fun _ => False

def position : Stage → Bool → Bool
  | misplaced | aimless => fun _ => false
  | _ => id

def here (v : Stage) (side : Bool) :=
  ∃ hand, present v hand ∧ position v hand = side

def pair (v : Stage) := ∃ i j, i ≠ j ∧ present v i ∧ present v j

theorem translation (v : Stage) :
    (place v ↔ here v false ∧ here v true) ∧ (two v ↔ pair v) := by
  cases v <;> simp [place,here,two,pair,present,position,Bool.exists_bool]

theorem count {X : Type} (holds : X → Prop) (loc : X → Bool)
    (left : ∃ x, holds x ∧ loc x = false) (right : ∃ x, holds x ∧ loc x = true) :
    ∃ i j, i ≠ j ∧ holds i ∧ holds j := by
  obtain ⟨i,h,e⟩ := left
  obtain ⟨j,k,z⟩ := right
  refine ⟨i,j,?_,h,k⟩
  rintro rfl
  rw [e] at z
  cases z

theorem use_of_proof (obs : Stage → Signs) (p : Knows obs AllCases yes place display) :
    proof obs ∧ Knows obs AllCases yes two display := by
  have step (v) (h : place v) : two v := by
    obtain ⟨l,r⟩ := (translation v).1.mp h
    exact (translation v).2.mpr (count (present v) (position v) l r)
  have done : proof obs := ⟨⟨misplaced,.inr (.inl rfl),by simp [place]⟩,p,step⟩
  exact ⟨done,speaker obs done⟩

def audience (v : Stage) := here v false ∧ here v true

theorem independent_evidence :
    Knows audience AllCases yes place display ∧
    ¬ Knows audience AllCases yes awake display ∧
    ¬ ∃ f : Signs → Prop, ∀ v, audience v ↔ f (alter misplaced v) := by
  have good : audience display := (translation _).1.mp (.inl rfl)
  have restingSame : audience resting = audience display :=
    propext <| iff_of_true ((translation resting).1.mp (.inr (.inr rfl))) good
  refine ⟨⟨trivial,.inl rfl,?_⟩,fun h => h.2.2 resting ⟨trivial,restingSame⟩ trivial,?_⟩
  · intro v h
    apply (translation _).1.mpr
    change audience v
    rw [h.2]
    exact good
  rintro ⟨f,k⟩
  have bad := (translation misplaced).1.mpr ((k misplaced).mpr ((k display).mp good))
  simp [place] at bad

end Exchange

end Philosophy.Arguments.Dream
end
