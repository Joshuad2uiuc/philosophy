module

public import Philosophy.Arguments.MultipleRealizability.Reconstruction

/-!
# Putnam — Multiple realizability

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.MultipleRealizability

/-!
## Alternative premises

Do two locally separable designs necessarily admit a single physical threshold for pain?
-/

namespace Alternatives
open Reconstruction Reconstruction.Design
def Fits (f : Physical → Nat) := ∃ k, ∀ x, Pain x ↔ k ≤ f x
def rescale (u v : Nat → Nat) (x : Physical) :=
  match x.design with
  | mammal => u (level x)
  | mollusc => v (level x)

theorem exact_separation (u v : Nat → Nat) :
    Fits (rescale u v) ↔ max (u 0) (v 1) < min (u 2) (v 3) := by
  constructor
  · rintro ⟨k,h⟩
    have ha : k ≤ u 2 := (h a).mp rfl
    have hb : k ≤ v 3 := (h b).mp rfl
    have hc : ¬ k ≤ u 0 := fun t => Bool.noConfusion ((h ⟨mammal,false,false⟩).mpr t)
    have hd : ¬ k ≤ v 1 := fun t => Bool.noConfusion ((h ⟨mollusc,true,false⟩).mpr t)
    omega
  intro sep
  refine ⟨min (u 2) (v 3), ?_⟩
  rintro ⟨d,w,m⟩
  cases d <;> cases w <;> simp [Pain, readRole, rescale, level] <;> omega

theorem common_scale (u : Nat → Nat) (inc : ∀ x y, x < y → u x < u y) :
    Fits (rescale u u) := by
  apply (exact_separation _ _).mpr
  have a := inc 0 1 (by decide)
  have b := inc 1 2 (by decide)
  have c := inc 2 3 (by decide)
  omega

theorem offsets (n : Nat) :
    (Fits (rescale id (fun z => z+n)) ↔ n = 0) ∧
    ∀ d, ∃ k, ∀ x : Physical, x.design = d → (Pain x ↔ k ≤ rescale id (fun z => z+n) x) := by
  constructor
  · rw [exact_separation]
    simp only [id]
    omega
  intro d
  refine ⟨if d = mammal then 2 else 2+n, ?_⟩
  rintro ⟨d',w,m⟩ eq
  change d' = d at eq
  subst d'
  cases d <;> cases w <;> simp [Pain, readRole, rescale, level] <;> omega

theorem shifted_vocabulary :
    ¬ Fits (rescale id (fun z => z+2)) ∧
    Correlate Pain (unions (rescale id (fun z => z+2))) := by
  refine ⟨fun h => Nat.noConfusion ((offsets 2).1.mp h),
    Pain, ⟨fun k => k = 2 ∨ k = 5, ?_⟩,fun _ => Iff.rfl⟩
  rintro ⟨d,w,m⟩
  cases d <;> cases w <;> simp [Pain, readRole, rescale, level]
end Alternatives

/-!
## Boundary case

Can restored movement tell us whether a silent animal registered an earlier injury?
-/

namespace Boundary
open Reconstruction

def sensed (openPath : Bool) (i : Input) : Input :=
  {i with damage := openPath && i.damage}

def visible (motor openPath : Bool) (x : Physical) : List Input → List Bool
  | [] => []
  | i :: rest =>
    let j := sensed openPath i
    let y := update x j
    (motor && withdraw y j) :: visible motor openPath y rest

theorem blocked (x y : Physical) (s t : Bool) (history : List Input) :
    visible false s x history = visible false t y history := by
  induction history generalizing x y with
  | nil => rfl
  | cons i rest ih =>
    simp only [visible,Bool.false_and]
    rw [ih _ (update y (sensed t i))]

theorem restore (x : Physical) (history : List Input) :
    visible true true x history = behavior x history := by
  induction history generalizing x with
  | nil => rfl
  | cons i rest ih => simp [visible,behavior,sensed,ih]

def hit : Input := ⟨true,false,false⟩
def restCue : Input := ⟨false,false,false⟩
def warning : Input := ⟨false,true,false⟩
def trial (x : Physical) (s : Bool) := update x (sensed s hit)
def now (x : Physical) := withdraw x restCue

theorem latent (x : Physical) (s : Bool) :
    readRole (trial x s) = ⟨s,s || (readRole x).learned⟩ ∧
    now (trial x s) = s ∧ (Pain (trial x s) ↔ s = true) := by
  have h : readRole (trial x s) = ⟨s,s || (readRole x).learned⟩ := by
    unfold trial
    rw [(realizes _ _).1]
    simp [functionalStep,sensed,hit]
  refine ⟨h,?_,?_⟩
  · unfold now
    rw [(realizes _ _).2,h]
    simp [avoid,restCue]
  · unfold Pain
    rw [h]

theorem hidden (x : Physical) :
    (∀ history, visible false true x history = visible false false x history) ∧
    Pain (trial x true) ∧ ¬ Pain (trial x false) ∧
    now (trial x true) ≠ now (trial x false) := by
  refine ⟨blocked _ _ _ _, (latent _ _).2.2.mpr rfl,
    fun h => Bool.noConfusion ((latent _ _).2.2.mp h),?_⟩
  rw [(latent _ _).2.1,(latent _ _).2.1]
  decide

def later (x : Physical) (s : Bool) := behavior (trial x s)

theorem delay (x : Physical) (s : Bool) :
    later x s [restCue] = [false] ∧
    later x s [warning] = [s || (readRole x).learned] ∧
    later x s [hit] = [true] := by
  unfold later
  rw [whole_history,whole_history,whole_history,(latent _ _).1]
  simp [prediction,functionalStep,avoid,restCue,warning,hit]

theorem complete_history (x y : Physical) (s t : Bool) :
    (∀ h, later x s h = later y t h) ↔
      (s || (readRole x).learned) = (t || (readRole y).learned) := by
  constructor
  · intro h
    have e := h [warning]
    rw [(delay _ _).2.1,(delay _ _).2.1] at e
    exact (List.cons.inj e).1
  · intro e h
    unfold later
    rw [whole_history,whole_history,(latent _ _).1,(latent _ _).1,e]
    cases h <;> rfl

theorem memory (x : Physical) :
    (∀ h, later x true h = later x false h) ↔ (readRole x).learned = true := by
  rw [complete_history]
  cases (readRole x).learned <;> decide

def novice : Physical := ⟨.mammal,false,false⟩
theorem witnesses :
    later novice true [warning] ≠ later novice false [warning] ∧
    (∀ h, later a true h = later a false h) ∧
    ¬ Correlate Pain (unions behavior) ∧ Correlate Pain (atoms now) := by
  refine ⟨by decide,(memory a).mpr rfl,?_,?_⟩
  · intro c
    have e := funext ((memory a).mpr rfl)
    exact (hidden a).2.2.1 ((disjunction_iff _ _).mp c _ _ e (hidden a).2.1)
  · refine ⟨Pain,⟨true,?_⟩, fun _ => Iff.rfl⟩
    intro x
    unfold Pain now
    rw [(realizes _ _).2]
    simp [avoid,restCue]

theorem across_designs :
    fine a ≠ fine b ∧
    ∀ s, now (trial a s) = now (trial b s) ∧
      ∀ h, later a s h = later b s h := by
  refine ⟨multiple_realization.2.2.2.1,fun s => ⟨?_,(complete_history _ _ _ _).mpr rfl⟩⟩
  rw [(latent _ _).2.1,(latent _ _).2.1]

def training (x : Physical) := (readRole x).learned
def stateFor (alarm trained : Bool) : Physical := ⟨.mammal,alarm,trained⟩

theorem crossed :
    (∀ alarm trained, now (stateFor alarm trained) = alarm ∧
       training (stateFor alarm trained) = trained) ∧
    ¬ Correlate Pain (unions training) ∧
    ¬ Correlate (fun x => training x = true) (unions now) := by
  refine ⟨fun a t => ⟨?_,rfl⟩,?_,?_⟩
  · cases a <;> cases t <;> rfl
  · intro h
    have bad := (disjunction_iff _ _).mp h (stateFor true false) novice rfl rfl
    cases bad
  · intro h
    have bad := (disjunction_iff _ _).mp h (stateFor false true) novice rfl rfl
    cases bad

theorem original_control :
    (∀ h, behavior a h = behavior (stateFor false true) h) ∧
    now a ≠ now (stateFor false true) ∧
    (∀ h, behavior a h = behavior b h) ∧ now a = now b ∧
    ¬ Correlate Pain (atoms fine) ∧ Correlate Pain threshold := by
  exact ⟨(memory a).mpr rfl, by decide,multiple_realization.1,rfl,
    multiple_realization.2.2.2.2.1,common_magnitude.2.2.1⟩

/-- Goal priority is a restricted environment, rather than damage
    to the motor path. Leaving that environment can separate them. -/
theorem priority (x : Physical) :
    (∀ h : List Input, (∀ i ∈ h, i.urgent = true) →
       visible true true x h = visible false true x h) ∧
    visible true true x [hit] ≠ visible false true x [hit] := by
  constructor
  · intro h
    induction h generalizing x with
    | nil => intro; rfl
    | cons i t ih =>
      intro u
      have r := ih (update x (sensed true i)) (fun j h => u j (List.mem_cons_of_mem _ h))
      have stop : withdraw (update x (sensed true i)) (sensed true i) = false := by
        rw [(realizes _ _).2]
        simp [avoid,sensed,u i (List.mem_cons_self)]
      simp only [visible,r,stop,Bool.false_and,Bool.true_and]
  · intro h
    rw [restore,whole_history] at h
    simp [visible,prediction,avoid,functionalStep,hit] at h

def reachable (x : Physical) := ∃ y i, update y i = x
def recovers (f g : Physical → Bool) :=
  ∀ x y, reachable x → reachable y → f x = f y → g x = g y

theorem image :
    (∀ x, reachable x → now x = true → training x = true) ∧
    ¬ reachable (stateFor true false) ∧ ¬ recovers training now ∧
    ¬ recovers now training := by
  have law : ∀ x, reachable x → now x = true → training x = true := by
    rintro _ ⟨y,i,rfl⟩
    unfold now training
    rw [(realizes _ _).2,(realizes _ _).1]
    simp [avoid,restCue,functionalStep]
    intro h
    simp [h]
  have live : reachable a := ⟨novice,hit,rfl⟩
  have quiet : reachable (stateFor false true) := ⟨a,restCue,rfl⟩
  have noviceLive : reachable novice := ⟨novice,restCue,rfl⟩
  exact ⟨law,fun h => Bool.noConfusion (law _ h rfl),
    fun h => Bool.noConfusion (h _ _ live quiet rfl),
    fun h => Bool.noConfusion (h _ _ quiet noviceLive rfl)⟩
end Boundary

/-!
## Related arguments

Which physical state counts as pain for an individual whose own responses depart from the
responses typical of the species?
-/

namespace Exchange
open Reconstruction

open Design
def cue (d : Bool) : Input := ⟨d,false,false⟩
def setting : Design → Bool
  | mammal => true
  | mollusc => false

-- Without warning or a competing goal, the wire has the indicated
-- setting exactly when there is damage, and prompts withdrawal at rest.
def occupies (d : Design) (v : Bool) :=
  (∀ x : Physical, x.design = d → ∀ hit, (update x (cue hit)).wire = v ↔ hit = true) ∧
  (∀ mem, withdraw ⟨d,v,mem⟩ (cue false) = true)

theorem causes (d : Design) (v : Bool) : occupies d v ↔ v = setting d := by
  constructor
  · intro h
    have e := (h.1 ⟨d,true,true⟩ rfl true).mpr rfl
    cases d <;> exact e.symm
  rintro rfl
  constructor
  · rintro ⟨d,w,m⟩ e hit
    change d = _ at e
    subst d
    cases hit <;> cases ‹Design› <;> simp [update,cue,setting]
  intro mem
  cases d <;> cases mem <;> rfl

structure Member where
  lineage : Design
  state : Physical

def fixed (x : Member) := x.state.wire
def current (x : Member) := x.state.design
def body (x : Member) := x.lineage
def byGroup (g : Member → Design) (x : Member) := occupies (g x) (fixed x)
def kind (g : Member → Design) (x : Member) := (g x, fixed x)

theorem individual (x : Member) : byGroup current x ↔ Pain x.state := by
  rw [byGroup,causes]
  rcases x with ⟨l,⟨d,w,m⟩⟩
  cases d <;> cases w <;> simp [current, fixed, setting, Pain, readRole]

theorem typical (g : Member → Design) :
    Local (byGroup g) g fixed ∧ Correlate (byGroup g) (unions (kind g)) := by
  have localFit : Local (byGroup g) g fixed := by
    intro d
    refine ⟨setting d,?_⟩
    intro x e
    rw [byGroup,causes,e]
  exact ⟨localFit,local_to_union localFit⟩

def mamm : Member := ⟨mammal,a⟩
def oct : Member := ⟨mollusc,b⟩
def unusual : Member := ⟨mammal,⟨mollusc,true,false⟩⟩

theorem old_test (g : Member → Design) (m : g mamm = mammal) (o : g oct = mollusc) :
    byGroup g mamm ∧ byGroup g oct ∧
    (∀ inputs, behavior mamm.state inputs = behavior oct.state inputs) ∧
    ¬Correlate (byGroup g) (atoms (kind g)) := by
  have yes : byGroup g mamm := (causes _ _).mpr (by rw [m]; rfl)
  have also : byGroup g oct := (causes _ _).mpr (by rw [o]; rfl)
  refine ⟨yes,also,multiple_realization.1,?_⟩
  intro h
  have eq := congrArg Prod.fst (((single_iff _ yes).mp h).2 oct also)
  change g oct = g mamm at eq
  rw [m,o] at eq
  contradiction

def quietOct : Member := ⟨mollusc,unusual.state⟩

theorem exception :
    byGroup body unusual ∧ ¬byGroup current unusual ∧
    ¬byGroup body quietOct ∧ byGroup current mamm ∧
    (∀ inputs, behavior unusual.state inputs = behavior quietOct.state inputs) ∧
    withdraw unusual.state (cue false) = false ∧
    (update unusual.state (cue true)).wire ≠ fixed unusual ∧
    update unusual.state (cue false) = unusual.state := by
  simp [byGroup,causes,body,unusual,quietOct,mamm,current,fixed,a,setting,
    withdraw,update,cue]

theorem crossing :
    ¬Correlate (byGroup current) (unions (kind body)) ∧
    ¬Correlate (byGroup body) (unions (kind current)) ∧
    ¬Correlate (byGroup body) (unions Member.state) := by
  obtain ⟨y,n,q,c,_⟩ := exception
  exact ⟨fun h => n ((disjunction_iff _ _).mp h mamm unusual rfl c),
    fun h => q ((disjunction_iff _ _).mp h unusual quietOct rfl y),
    fun h => q ((disjunction_iff _ _).mp h unusual quietOct rfl y)⟩

def votes (ds : List Design) (v : Bool) := (ds.map setting).count v
def wins (ds : List Design) (v : Bool) := votes ds (!v) < votes ds v
def normal (ds : List Design) (d : Design) := wins ds (setting d)
def survey (ds : List Design) (x : Member) := wins ds (fixed x)

theorem choice (ds : List Design) (d : Design) (best : normal ds d) (x : Member) :
    survey ds x ↔ occupies d (fixed x) := by
  rw [causes]
  change wins ds (setting d) at best
  constructor
  · intro h
    have e : wins ds (fixed x) := h
    cases a₁ : fixed x <;> cases a₂ : setting d <;> first | rfl | skip
    · rw [a₁] at e; rw [a₂] at best
      exact (Nat.lt_asymm e best).elim
    rw [a₁] at e; rw [a₂] at best
    exact (Nat.lt_asymm e best).elim
  intro e
  unfold survey
  rwa [e]

def neighbors : List Design := [mollusc,mollusc,mammal]
def community := current unusual :: neighbors
def rest := [mammal,mammal,mammal,mammal,mammal]
def species := community ++ rest

theorem nested :
    species = community ++ rest ∧
    normal community mollusc ∧ normal species mammal ∧
    normal neighbors mollusc ∧ normal (neighbors ++ rest) mammal ∧
    survey species unusual ∧ ¬survey community unusual ∧
    survey (neighbors ++ rest) unusual ∧ ¬survey neighbors unusual := by
  simp [survey,normal,wins,votes,community,species,neighbors,rest,setting,
    unusual,current,fixed]

theorem dissent :
    normal [mollusc,mammal,mammal,mammal] mammal ∧ normal [mammal,mammal,mammal] mammal ∧
    normal [mollusc,mollusc] mollusc ∧
    normal [mollusc,mollusc,mammal] mollusc ∧
    (∀ d, ¬normal [mollusc,mammal] d) := by
  simp [normal,setting,wins,votes]
  intro d; cases d <;> decide

-- Our population, membership, typicality, natural kind.
structure Weights where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def humanAgainstGenus (w : Weights) := w.a+w.b+w.d > w.b+w.c+w.d
def robotAgainstUs (w : Weights) := w.b+w.c > w.a+w.d
def martianAgainstBoth (w : Weights) :=
  w.b+w.d > w.a+w.d ∧ w.b+w.d > w.b+w.c
def rankings (w : Weights) :=
  humanAgainstGenus w ∧ robotAgainstUs w ∧ martianAgainstBoth w ∧
  w.a+w.b+w.d > w.b+w.c ∧ w.b+w.c+w.d > w.a+w.d
def lower (w : Weights) :=
  0 < w.c ∧ 0 < w.a ∧ w.a < w.b ∧ w.a < w.d ∧ w.c < w.b ∧ w.c < w.d

theorem conflict (w : Weights) (limit : w.b ≤ w.d) :
    (robotAgainstUs w → w.c > w.a) ∧ ¬(robotAgainstUs w ∧ humanAgainstGenus w) := by
  unfold robotAgainstUs humanAgainstGenus
  omega

theorem exact_ranks (w : Weights) :
    rankings w ↔ w.a > w.c ∧ w.b > w.d + (w.a-w.c) ∧ w.d > w.c := by
  unfold rankings humanAgainstGenus robotAgainstUs martianAgainstBoth
  omega

def balanced : Weights := ⟨2,3,1,3⟩
def weighted : Weights := ⟨2,5,1,3⟩
def equal : Weights := ⟨1,1,1,1⟩

theorem repair :
    lower balanced ∧ lower weighted ∧
    (equal.b+equal.d = equal.a+equal.d ∧ equal.b+equal.d = equal.b+equal.c) ∧
    martianAgainstBoth balanced ∧ humanAgainstGenus balanced ∧
    ¬robotAgainstUs balanced ∧ rankings weighted ∧
    balanced.b+balanced.c+balanced.d > balanced.a+balanced.d ∧
    equal.a+equal.b+equal.d > equal.b+equal.d := by
  simp [lower,balanced,equal,weighted,rankings,humanAgainstGenus,
    robotAgainstUs,martianAgainstBoth]

-- Compare a typical role in a species with a rival typical role in a genus.
def selected (w : Weights) (x : Member) :=
  if w.b+w.c+w.d < w.a+w.b+w.d then body x else current x

theorem application (w : Weights) (ok : rankings w) :
    (∀ x, byGroup (selected w) x ↔ byGroup body x) ∧
    byGroup (selected w) unusual ∧ ¬byGroup current unusual ∧
    ¬Correlate (byGroup (selected w)) (atoms (kind (selected w))) ∧
    Correlate (byGroup (selected w)) (unions (kind (selected w))) ∧
    ¬Correlate (byGroup (selected w)) (unions Member.state) := by
  have e : selected w = body := by
    funext x
    have p := ok.1
    unfold humanAgainstGenus at p
    simp [selected,p]
  rw [e]
  exact ⟨fun _ => Iff.rfl, exception.1,exception.2.1,
    (old_test body rfl rfl).2.2.2,(typical _).2,crossing.2.2⟩

theorem alternative :
    martianAgainstBoth ⟨1,5,2,3⟩ ∧ robotAgainstUs ⟨1,5,2,3⟩ ∧
    ¬humanAgainstGenus ⟨1,5,2,3⟩ ∧
    ¬byGroup (selected ⟨1,5,2,3⟩) unusual ∧
    byGroup (selected weighted) unusual := by
  exact ⟨by simp [martianAgainstBoth], by simp [robotAgainstUs],
    by simp [humanAgainstGenus],exception.2.1,(application _ repair.2.2.2.2.2.2.1).2.1⟩

def levelCut (f : Member → Prop) :=
  ∃ k, ∀ x, f x ↔ k ≤ level x.state

theorem common_cut :
    Correlate (byGroup current) levelCut ∧ ¬Correlate (byGroup body) levelCut ∧
    ¬Correlate (byGroup current) (atoms (kind current)) := by
  obtain ⟨f,⟨k,test⟩,h⟩ := common_magnitude.2.2.1
  refine ⟨⟨fun x => f x.state,⟨k,fun x => test x.state⟩,
    fun x => (individual x).trans (h x.state)⟩,?_,(old_test current rfl rfl).2.2.2⟩
  rintro ⟨p,⟨r,s⟩,e⟩
  have a := ((e unusual).trans (s unusual)).mp exception.1
  exact exception.2.2.1 (((e quietOct).trans (s quietOct)).mpr a)

theorem shared_thesis {J : Type} (target : J → Member → Prop) (pain : J)
    (allowed : (Member → Prop) → Prop) (g : Member → Design)
    (link : ∀ x, target pain x ↔ byGroup g x)
    (miss : ¬Correlate (byGroup g) allowed) :
    ¬∀ j, Correlate (target j) allowed := by
  intro h
  obtain ⟨f,hf,e⟩ := h pain
  exact miss ⟨f,hf,fun x => (link x).symm.trans (e x)⟩

end Exchange

end Philosophy.Arguments.MultipleRealizability
end
