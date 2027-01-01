module

public import Philosophy.Arguments.ExternalWorld.Reconstruction

/-!
# Moore — Proof of an external world

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ExternalWorld

/-!
## Alternative premises

Does presupposing two external things let Moore know he has displayed two hands?
-/

namespace Alternatives
open Reconstruction Reconstruction.Case
deriving instance DecidableEq for Reconstruction.Case
-- The first component distinguishes hands (true) from props (false).
def scene : Scene Case (Bool × Bool) Unit where
  present w x := w = silent ∨ (w ≠ illusion ∧ x.1 = decide (w ≠ phantom))
  humanHand x := x.1 = true
  location w x := match w with
    | elsewhere => false
    | _ => x.2
  experiences w _ := w ≠ silent
def seems (w : Case) := w ≠ silent
def filtered := presuppose seems (external scene)

theorem objects (w : Case) : external scene w ↔ w ≠ illusion := by
  constructor
  · rintro ⟨x,_,_,⟨h,_⟩,_⟩ rfl
    simp [scene] at h
  · intro h
    let b := decide (w ≠ phantom)
    have i (a : Bool) : independent scene (b,a) :=
      ⟨silent,Or.inl rfl,fun _ e => e rfl⟩
    exact ⟨(b,false),(b,true),fun e => Bool.noConfusion (congrArg Prod.snd e),
      ⟨Or.inr ⟨h,rfl⟩,i _⟩,Or.inr ⟨h,rfl⟩,i _⟩

theorem error :
    know display filtered (external scene) ∧ filtered phantom ∧
    ¬ know display filtered (twoHands scene) := by
  have h : filtered phantom := ⟨by simp [seems],(objects _).mpr (by decide)⟩
  refine ⟨⟨⟨by simp [seems],(objects _).mpr (by decide)⟩,
    fun _ hw => hw.2⟩,h,fun k => ?_⟩
  obtain ⟨x,_,_,⟨p,q⟩,_⟩ := k.2 _ h
  simp [scene] at p q
  exact Bool.noConfusion (p.symm.trans q)

theorem location_matters :
    let cleaned := presuppose filtered (fun w => w ≠ phantom)
    know display cleaned (twoHands scene) ∧ ¬ know display cleaned (gestures scene) := by
  refine ⟨⟨⟨⟨by simp [seems],(objects _).mpr (by decide)⟩,
    by decide⟩,?_⟩,fun k => ?_⟩
  · rintro w ⟨⟨_,e⟩,h⟩
    have p (a : Bool) : scene.present w (true,a) :=
      Or.inr ⟨(objects w).mp e,by simp [h]⟩
    exact ⟨(true,false),(true,true),by decide,⟨p _,rfl⟩,p _,rfl⟩
  · obtain ⟨x,_,_,h⟩ := (k.2 elsewhere
      ⟨⟨by simp [seems],(objects _).mpr (by decide)⟩,by decide⟩).2
    contradiction

theorem reliable (e : Event Case) (h : e display) :
    know display (presuppose filtered e) (gestures scene) ↔
    ¬ e phantom ∧ ¬ e elsewhere := by
  constructor
  · intro k
    constructor
    · intro p
      obtain ⟨x,a,b,_⟩ := (k.2 phantom ⟨error.2.1,p⟩).1
      simp [scene] at a b
      exact Bool.noConfusion (a.symm.trans b)
    · intro p
      obtain ⟨x,_,_,a⟩ := (k.2 elsewhere
        ⟨⟨by simp [seems],(objects _).mpr (by decide)⟩,p⟩).2
      contradiction
  · rintro ⟨p,q⟩
    refine ⟨⟨error.1.1,h⟩,?_⟩
    rintro w ⟨⟨s,o⟩,a⟩
    have i := (objects w).mp o
    cases w
    · exact ⟨⟨(true,false),by simp [scene],rfl,rfl⟩,
        ⟨(true,true),by simp [scene],rfl,rfl⟩⟩
    · exact (q a).elim
    · exact (i rfl).elim
    · exact (p a).elim
    · exact (s rfl).elim
end Alternatives

/-!
## Boundary case

Must both hands coexist in one possibility without any experience?
-/

namespace Boundary
open Reconstruction
variable {W X M : Type} (s : Scene W X M)

/- Location is unused by the silence test. -/
def together : Scene W (X × X) M where
  present w p := s.present w p.1 ∧ s.present w p.2
  humanHand _ := False
  location w p := s.location w p.1
  experiences := s.experiences

def stronger (w : W) :=
  ∃ x y, x ≠ y ∧ s.present w x ∧ s.present w y ∧ independent (together s) (x,y)

theorem original (w : W) (h : stronger s w) : external s w := by
  obtain ⟨x,y,d,a,b,v,⟨u,t⟩,sil⟩ := h
  exact ⟨x,y,d,⟨a,v,u,sil⟩,b,v,t,sil⟩

theorem pair_test (people : List M) (all : ∀ i, i ∈ people)
    (x y : X) (real : ∃ w, s.present w x ∧ s.present w y) :
    independent (together s) (x,y) ↔
    separately (together s) (x,y) ∧ combine (together s) (x,y) := by
  constructor
  · rintro ⟨v,p,quiet⟩
    exact ⟨fun i => ⟨v,p,quiet i⟩,
      fun _ _ _ _ => ⟨v,p,fun i h => False.elim (quiet i h)⟩⟩
  · exact fun h => (joint_iff _ real h.2 people all).mpr h.1

inductive Index where
  | display | elsewhere | awake (i : Bool) | alone (x : Bool) | rest

def laboratory (allow : Prop) : Scene Index Bool Bool where
  present w x := match w with
    | .alone y => x = y
    | .rest => allow
    | _ => True
  humanHand _ := True
  location w x := match w with
    | .elsewhere => false
    | _ => x
  experiences w i := match w with
    | .alone _ | .rest => False
    | .awake j => i = j
    | _ => True

def info : Event Index := fun w => w = .display

theorem proof (allow : Prop) :
    let b := laboratory allow
    tests .display info (gestures b) (external b) ∧ know .display info (external b) := by
  let b := laboratory allow
  have each : ∀ x, b.humanHand x → separately b x :=
    fun x _ _ => ⟨.alone x,rfl,id⟩
  have mix : ∀ x, b.humanHand x → combine b x :=
    fun x _ _ _ _ _ => ⟨.alone x,rfl,fun _ h => False.elim h⟩
  have other : ∃ v, twoHands b v ∧ ¬ gestures b v := by
    refine ⟨.elsewhere,⟨false,true,by decide,⟨True.intro,True.intro⟩,True.intro,True.intro⟩,?_⟩
    rintro ⟨_,_,_,_,bad⟩
    exact Bool.false_ne_true bad
  have h : know .display info (gestures b) := by
    refine ⟨rfl,?_⟩
    rintro _ rfl
    exact ⟨⟨false,True.intro,True.intro,rfl⟩,⟨true,True.intro,True.intro,rfl⟩⟩
  exact (moore b [true,false] (by intro i; cases i <;> simp) each mix other h).2

theorem one_mind (allow : Prop) : separately (together (laboratory allow)) (false,true) := by
  intro i
  refine ⟨.awake (!i),⟨True.intro,True.intro⟩,?_⟩
  change i ≠ !i
  cases i <;> decide

theorem comparison (allow : Prop) : stronger (laboratory allow) .display ↔ allow := by
  constructor
  · rintro ⟨x,y,d,_,_,w,⟨a,b⟩,silent⟩
    cases w with
    | display | elsewhere => exact False.elim (silent true True.intro)
    | awake i => exact False.elim (silent i rfl)
    | alone z => exact False.elim (d (a.trans b.symm))
    | rest => exact a
  · exact fun h => ⟨false,true,by decide,True.intro,True.intro,
        .rest,⟨h,h⟩,fun _ => id⟩

theorem broader :
    know false (fun _ => True) (gestures relay) ∧
    know false (fun _ => True) (twoHands relay) ∧
    (∀ x, ¬ independent relay x) ∧ ¬ external relay false := by
  have k : know false (fun _ => True) (gestures relay) :=
    ⟨True.intro,fun _ _ => separate_only.1⟩
  refine ⟨k,closure k (count_hands relay),?_,separate_only.2.2.2⟩
  rintro x ⟨w,_,quiet⟩
  exact quiet w rfl
theorem repair (allow : Prop) :
    let b := laboratory allow
    combine (together b) (false,true) ↔ know .display info (stronger b) := by
  let b := laboratory allow
  have result := pair_test b [true,false] (by intro i; cases i <;> simp)
    false true ⟨.display,True.intro,True.intro⟩
  constructor
  · intro mix
    have both := result.mpr ⟨one_mind allow,mix⟩
    refine ⟨rfl,?_⟩
    rintro _ rfl
    exact ⟨false,true,by decide,True.intro,True.intro,both⟩
  · intro h
    have p := (comparison allow).mp (h.2 .display rfl)
    exact (result.mp ⟨.rest,⟨p,p⟩,fun _ => id⟩).2

def dependent : Scene Index Bool Bool :=
  { laboratory False with experiences := fun w i =>
      match w with
      | .awake j => i = j
      | _ => True }

theorem distinct_premise :
    tests .display info (gestures dependent) (twoHands dependent) ∧
    (∀ x, ¬ independent dependent x) ∧ ¬ external dependent .display := by
  have no : ∀ x, ¬ independent dependent x := by
    rintro x ⟨w,_,quiet⟩
    cases w with
    | awake i => exact quiet i rfl
    | _ => exact quiet true True.intro
  refine ⟨⟨?_,(proof False).1.2.1,count_hands _⟩,no,?_⟩
  · refine ⟨.elsewhere,⟨false,true,by decide,⟨True.intro,True.intro⟩,True.intro,True.intro⟩,?_⟩
    rintro ⟨_,_,_,_,bad⟩
    exact Bool.false_ne_true bad
  · rintro ⟨x,_,_,⟨_,i⟩,_⟩
    exact no x i

end Boundary

/-!
## Related arguments

Can one and the same interpretation of hand supply both Moore's known premise and his inference
to external things?
-/

namespace Exchange
open Reconstruction

inductive World where
  | ordinary | dependent | crowded | displaced | dark | empty | missed
  deriving DecidableEq
open World
abbrev Token := Bool × Bool

def present : World → Token → Prop
  | ordinary,x | displaced,x | dark,x => x.1 = true
  | dependent,x | missed,x => x.1 = false
  | crowded,_ => True
  | empty,_ => False

def locations : World → Token → Bool
  | displaced,_ => false
  | crowded,x => if x.1 then false else x.2
  | _,x => x.2

def conscious (w : World) := w ≠ dark ∧ w ≠ empty

def scene (kind : Token → Prop) : Scene World Token Unit :=
  ⟨present,kind,locations,fun w _ => conscious w⟩
abbrev broad := scene (fun _ => True)
abbrev strict := scene (fun x => x.1 = true)

theorem autonomy (k : Token → Prop) (x : Token) :
    independent (scene k) x ↔ x.1 = true := by
  constructor
  · rintro ⟨w,h,s⟩
    have n : ¬conscious w := s ()
    change present w x at h
    cases w <;> simp [conscious,present] at n h ⊢ <;> assumption
  exact fun e => ⟨dark,e,fun _ h => h.1 rfl⟩

theorem in_common (k : Token → Prop) (w : World) :
    external (scene k) w ↔ external broad w := by
  simp only [external,pair,autonomy]
  exact Iff.rfl

theorem anywhere :
    (∀ x, broad.humanHand x → ∃ y, broad.humanHand y ∧ independent broad y) ∧
    (∀ i, ¬ broad.experiences empty i) ∧
    gestures broad dependent ∧ ¬ external broad dependent := by
  refine ⟨fun _ _ => ⟨(true,true),trivial,(autonomy ..).mpr rfl⟩,fun _ h => h.2 rfl,
    ⟨⟨(false,false),rfl,trivial,rfl⟩,⟨(false,true),rfl,trivial,rfl⟩⟩,?_⟩
  rintro ⟨x,_,_,⟨h,a⟩,_⟩
  exact Bool.noConfusion ((show x.1 = false from h).symm.trans ((autonomy ..).mp a))

def seen (w : World) (x : Token) := present w x ∧ w ≠ missed ∧ conscious w

theorem unseen :
    seen dependent (false,true) ∧
    present missed (false,true) ∧ ¬seen missed (false,true) ∧
    ¬ independent broad (false,true) ∧ independent broad (true,true) :=
  ⟨⟨rfl,by decide,by simp [conscious]⟩,rfl,fun h => h.2.1 rfl,
    fun h => Bool.noConfusion ((autonomy ..).mp h),(autonomy ..).mpr rfl⟩

theorem other (k : Token → Prop) (h : ∀ x, x.1 = true → k x) :
    ∃ w, twoHands (scene k) w ∧ ¬gestures (scene k) w := by
  refine ⟨displaced,⟨(true,false),(true,true),by decide,⟨rfl,h _ rfl⟩,rfl,h _ rfl⟩,?_⟩
  rintro ⟨_,_,_,_,z⟩
  exact Bool.noConfusion z

def evidence (w : World) := w = ordinary ∨ w = dependent
def audience (w : World) := evidence w ∨ w = crowded

theorem broad_proof :
    tests ordinary audience (gestures broad) (twoHands broad) ∧
    ¬entails (gestures broad) (external broad) ∧
    ¬know ordinary audience (external broad) := by
  refine ⟨⟨other _ (fun _ _ => trivial),⟨.inl (.inl rfl),?_⟩,count_hands _⟩,
    fun h => anywhere.2.2.2 (h _ anywhere.2.2.1),
    fun h => anywhere.2.2.2 (h.2 _ (.inl (.inr rfl)))⟩
  rintro _ ((rfl|rfl)|rfl)
  · exact ⟨⟨(true,false),rfl,trivial,rfl⟩,⟨(true,true),rfl,trivial,rfl⟩⟩
  · exact anywhere.2.2.1
  exact ⟨⟨(false,false),trivial,trivial,rfl⟩,⟨(false,true),trivial,trivial,rfl⟩⟩

theorem strict_proof (info : Event World) (h : know ordinary info (gestures strict)) :
    tests ordinary info (gestures strict) (twoHands strict) ∧
    tests ordinary info (gestures strict) (external strict) ∧
    know ordinary info (external strict) :=
  moore strict [()] (by simp)
    (fun _ k _ => ⟨dark,k,fun h => h.1 rfl⟩)
    (fun _ k _ _ _ _ => ⟨dark,k,fun _ h => (h.1 rfl).elim⟩)
    (other _ (fun _ => id)) h

theorem no_middle (p : Event World) :
    ¬ (know ordinary audience p ∧ entails p (external broad)) :=
  fun h => broad_proof.2.2 (closure h.1 h.2)

theorem middle :
    entails (gestures strict) (external broad) ∧
    ¬know ordinary audience (gestures strict) ∧
    ¬entails (gestures broad) (gestures strict) := by
  have k : entails (gestures strict) (external broad) := by
    intro w q
    apply (in_common _ _).mp
    exact external_pair strict [()] (by simp)
      (fun _ k _ => ⟨dark,k,fun h => h.1 rfl⟩)
      (fun _ k _ _ _ _ => ⟨dark,k,fun _ h => (h.1 rfl).elim⟩)
      w (count_hands _ _ q)
  exact ⟨k,fun h => no_middle _ ⟨h,k⟩,fun h =>
    broad_proof.2.1 (fun w d => k w (h w d))⟩

theorem here_now : gestures strict ordinary :=
  ⟨⟨(true,false),rfl,rfl,rfl⟩,⟨(true,true),rfl,rfl,rfl⟩⟩

theorem crowded_room :
    external broad crowded ∧ gestures broad crowded ∧
    twoHands strict crowded ∧ ¬gestures strict crowded := by
  refine ⟨⟨(true,false),(true,true),by decide,
    ⟨trivial,(autonomy ..).mpr rfl⟩,trivial,(autonomy ..).mpr rfl⟩,
    broad_proof.1.2.1.2 crowded (.inr rfl),
    ⟨(true,false),(true,true),by decide,⟨trivial,rfl⟩,trivial,rfl⟩,?_⟩
  rintro ⟨_,x,_,k,e⟩
  change (if x.1 then false else x.2) = true at e
  simp [show x.1 = true from k] at e

theorem withdrawal :
    know ordinary (presuppose evidence (external broad)) (gestures strict) ∧
    ¬know ordinary evidence (gestures strict) ∧
    ¬know ordinary (presuppose (presuppose audience (external broad)) (gestures broad))
      (gestures strict) := by
  refine ⟨⟨⟨.inl rfl,middle.1 _ here_now⟩,?_⟩,
    fun h => anywhere.2.2.2 (middle.1 _ (h.2 dependent (.inr rfl))),
    fun h => crowded_room.2.2.2 (h.2 crowded
      ⟨⟨.inr rfl,crowded_room.1⟩,crowded_room.2.1⟩)⟩
  rintro _ ⟨rfl|rfl,h⟩
  · exact here_now
  exact (anywhere.2.2.2 h).elim

def signal (w : World) := w = ordinary ∨ w = empty

theorem test :
    ¬ know ordinary signal (external broad) ∧
    tests ordinary (fun w => audience w ∧ signal w) (gestures strict) (external strict) ∧
    know ordinary (fun w => audience w ∧ signal w) (external broad) := by
  have k : know ordinary (fun w => audience w ∧ signal w) (gestures strict) := by
    refine ⟨⟨.inl (.inl rfl),.inl rfl⟩,?_⟩
    rintro _ ⟨h,rfl|rfl⟩
    · exact here_now
    simp [audience,evidence] at h
  refine ⟨?_,(strict_proof _ k).2.1,closure k middle.1⟩
  intro h
  obtain ⟨_,_,_,⟨no,_⟩,_⟩ := h.2 empty (.inr rfl)
  exact no

theorem public_limit (reading : Event World)
    (duplicate : reading ordinary → reading dependent) :
    ¬ know ordinary (fun w => audience w ∧ reading w) (gestures strict) :=
  fun k => anywhere.2.2.2 (middle.1 _ (k.2 dependent
    ⟨.inl (.inr rfl),duplicate k.1.2⟩))

namespace Watch
/-- Which mind is attending, if any, and whether the two hands are apart. -/
abbrev Case := Option Bool × Bool

def witness (w : Case) (i : Bool) (_ : Bool) := w.1 = some i

def house : Scene Case Bool Bool :=
  ⟨fun w _ => w.1 ≠ none,fun _ => True,fun w x => w.2 && x,fun w i => w.1 = some i⟩

def elsewhere (i : Bool) (x : Bool) :=
  ∃ w, house.present w x ∧ ¬ witness w i x ∧ ∃ j, j ≠ i ∧ witness w j x

theorem perceived (w : Case) (x : Bool) :
    house.present w x ↔ ∃ i, witness w i x := by
  rcases w with ⟨_|i,b⟩ <;> simp [house,witness]

theorem shift (x : Bool) (i : Bool) :
    elsewhere i x ∧ separately house x ∧ ¬independent house x ∧ ¬combine house x := by
  have sep : separately house x := by
    intro j
    exact ⟨(some (!j),true),by simp [house],by cases j <;> simp [house]⟩
  have n : ¬independent house x := by
    rintro ⟨w,k,m⟩
    obtain ⟨a,h⟩ := (perceived w x).mp k
    exact m a h
  exact ⟨⟨(some (!i),true),by simp [house],by cases i <;> simp [witness],
    !i,by cases i <;> decide,rfl⟩,sep,n,
    fun k => n ((joint_iff _ ⟨(some i,true),by simp [house]⟩ k
      [true,false] (by intro j; cases j <;> simp)).mpr sep)⟩

def outside (i : Bool) (w : Case) := pair (fun x => house.present w x ∧ elsewhere i x)
def showTime : Case := (some false,true)
def info (w : Case) := ∃ i, w = (some i,true)

theorem agreement :
    tests showTime info (gestures house) (twoHands house) ∧
    (∀ i, tests showTime info (gestures house) (outside i)) ∧
    (∀ i, ¬house.experiences (none,true) i) ∧ ¬external house showTime := by
  have k : know showTime info (gestures house) := by
    refine ⟨⟨false,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨false,by simp [house],trivial,rfl⟩,⟨true,by simp [house],trivial,rfl⟩⟩
  have ex : ∃ w, twoHands house w ∧ ¬gestures house w := by
    refine ⟨(some true,false),⟨false,true,by decide,⟨by simp [house],trivial⟩,
      by simp [house],trivial⟩,?_⟩
    rintro ⟨_,_,_,_,h⟩
    simp [house] at h
  refine ⟨⟨ex,k,count_hands _⟩,?_,(fun _ h => by cases h),?_⟩
  · intro i
    have step (w : Case) (h : twoHands house w) : outside i w := by
      obtain ⟨x,y,n,a,b⟩ := h
      exact ⟨x,y,n,⟨a.1,(shift x i).1⟩,b.1,(shift y i).1⟩
    obtain ⟨w,a,b⟩ := ex
    exact ⟨⟨w,step w a,b⟩,k,fun v g => step v (count_hands _ _ g)⟩
  rintro ⟨x,_,_,h,_⟩
  exact (shift x true).2.2.1 h.2

end Watch

namespace Bubble
/-- The actual object bursts as the viewer looks away.
Vary a different history at the very same instant. -/
inductive History where | actual | averted | silent
  deriving DecidableEq
def occurs (allow : Prop) (later : Bool) : Scene History Unit Unit :=
  ⟨(fun h _ => match h with
    | .actual => later = false
    | .averted => True
    | .silent => allow),fun _ => False,fun _ _ => false, fun h _ => h ≠ .silent⟩
def looking (h : History) (later : Bool) := h = .actual ∧ later = false

theorem burst (allow : Prop) :
    (∀ t, (occurs allow t).present .actual () ↔ looking .actual t) ∧
    ¬ (occurs allow true).present .actual () ∧
    (∀ t, (occurs allow t).present .averted () ∧ ¬looking .averted t) ∧
    (∀ t, independent (occurs allow t) () ↔ allow) := by
  refine ⟨fun t => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩,
    fun h => Bool.noConfusion h,fun _ => ⟨trivial,fun h => by cases h.1⟩,?_⟩
  intro t
  constructor
  · rintro ⟨h,p,n⟩
    cases h
    · exact (n () (by simp [occurs])).elim
    · exact (n () (by simp [occurs])).elim
    exact p
  exact fun a => ⟨.silent,a,fun _ h => h rfl⟩

end Bubble

theorem filter (r : Event World) (a : r ordinary) :
    (know ordinary (fun w => audience w ∧ r w) (external broad) ↔ ¬r dependent) ∧
    (know ordinary (fun w => audience w ∧ r w) (gestures strict) ↔
      ¬r dependent ∧ ¬r crowded) := by
  have i : audience ordinary ∧ r ordinary := ⟨.inl (.inl rfl),a⟩
  constructor
  · constructor
    · exact fun k h => anywhere.2.2.2 (k.2 _ ⟨.inl (.inr rfl),h⟩)
    intro n
    refine ⟨i,?_⟩
    rintro _ ⟨((rfl|rfl)|rfl),h⟩
    · exact middle.1 _ here_now
    · exact (n h).elim
    exact crowded_room.1
  constructor
  · exact fun k => ⟨fun h => anywhere.2.2.2 (middle.1 _ (k.2 _ ⟨.inl (.inr rfl),h⟩)),
      fun h => crowded_room.2.2.2 (k.2 _ ⟨.inr rfl,h⟩)⟩
  rintro ⟨n,m⟩
  refine ⟨i,?_⟩
  rintro _ ⟨((rfl|rfl)|rfl),h⟩
  · exact here_now
  · exact (n h).elim
  exact (m h).elim

end Exchange

end Philosophy.Arguments.ExternalWorld
end
