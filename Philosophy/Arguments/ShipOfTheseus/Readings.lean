module

public import Philosophy.Arguments.ShipOfTheseus.Reconstruction

/-!
# Plutarch and Hobbes — The Ship of Theseus

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ShipOfTheseus

/-!
## Alternative premises

Can treating the planks impartially select when the original ship disappears?
-/

namespace Alternatives
open Reconstruction
abbrev Layout := Bool × Bool
def old : Layout := (false,false)
def new : Layout := (true,true)
def middle (i : Bool) : Layout := (i,!i)
def route (i : Bool) (s : Stage 2) : Layout :=
  if changes s = 0 then old else if changes s = 1 then middle i else new
variable {U : Type}
def admissible (f : Layout → U) :=
  f old ≠ f new ∧ ∀ i, f (middle i) = f old ∨ f (middle i) = f new
def impartial (f : Layout → U) := ∀ a b, f (a,b) = f (b,a)
def late (f : Layout → U) := ∀ i, f (middle i) = f old
def early (f : Layout → U) := ∀ i, f (middle i) = f new

theorem endpoints (f : Layout → U) (h : f old ≠ f new) (i : Bool) :
    separates (fun s => f (route i s)) ∧ restores (fun s => f (route i s)) := by
  refine ⟨(separates_iff _).mpr (Ne.symm h), ?_⟩
  intro s t e
  simp only [route, (same_layout s t).mp e]

theorem favored : admissible Prod.fst ∧ ¬impartial (U := Bool) Prod.fst ∧
    ¬early (U := Bool) Prod.fst ∧ ¬late (U := Bool) Prod.fst := by
  refine ⟨⟨Bool.false_ne_true, fun i => ?_⟩, fun h => Bool.false_ne_true (h false true),
    fun h => Bool.false_ne_true (h false), fun h => Bool.false_ne_true (h true).symm⟩
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem classify (f : Layout → U) (h : admissible f) :
    impartial f ↔ early f ∨ late f := by
  constructor
  · intro symm
    have eq : ∀ i, f (middle i) = f (middle false) := by
      intro i
      cases i
      · rfl
      · exact symm true false
    rcases h.2 false with l|e
    · exact Or.inr (fun i => (eq i).trans l)
    · exact Or.inl (fun i => (eq i).trans e)
  · intro cut
    have eq : f (middle false) = f (middle true) := by
      rcases cut with e|l
      · exact (e false).trans (e true).symm
      · exact (l false).trans (l true).symm
    intro a b
    cases a <;> cases b
    · rfl
    · exact eq
    · exact eq.symm
    · rfl

theorem two_cuts :
    (∃ f : Layout → Bool, admissible f ∧ impartial f ∧ early f ∧ ¬late f) ∧
    (∃ f : Layout → Bool, admissible f ∧ impartial f ∧ late f ∧ ¬early f) := by
  refine ⟨⟨fun s => s.1 || s.2, ?_⟩,⟨fun s => s.1 && s.2, ?_⟩⟩ <;>
    simp +decide [admissible, impartial, early, late]
end Alternatives

/-!
## Boundary case

Does reassembling the old planks in a different order still force a break in the working ship’s
identity?
-/

namespace Boundary
open Reconstruction Reconstruction.Stage
variable {n : Nat} {U : Type}
abbrev Hull (n : Nat) := Fin n → Fin n × Bool

def fitted (f : Fin n → Fin n) : Stage n → Hull n
  | rebuilt => fun i => (f i,false)
  | afloat k => plank (afloat k)

def stock (s t : Hull n) :=
  ∀ p, (∃ i, s i = p) ↔ ∃ i, t i = p
def uses (relation : Hull n → Hull n → Prop) (f : Fin n → Fin n)
    (label : Stage n → U) :=
  ∀ s t, relation (fitted f s) (fitted f t) → label s = label t
def allOld (f : Fin n → Fin n) := ∀ j, ∃ i, f i = j

theorem original_place (f : Fin n → Fin n) :
    fitted f rebuilt = fitted f (first n) ↔ ∀ i, f i = i := by
  constructor
  · intro e i
    exact congrArg Prod.fst (congrFun e i)
  · intro e
    funext i
    exact Prod.ext (e i) rfl

theorem material_place (f : Fin n → Fin n) :
    stock (fitted f rebuilt) (fitted f (first n)) ↔ allOld f := by
  constructor
  · intro h j
    obtain ⟨k,hk⟩ := (h (j,false)).mpr ⟨j,rfl⟩
    exact ⟨k,congrArg Prod.fst hk⟩
  · intro h p
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,rfl⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,e⟩ := h j
      exact ⟨i,Prod.ext e rfl⟩

theorem collision {f : Fin n → Fin n} {label : Stage n → U}
    (sep : separates label) (old : allOld f) (restore : uses stock f label) :
    ¬preserves label (fun _ => True) := by
  intro keep
  have e := restore rebuilt (first n) ((material_place _).mpr old)
  exact (separates_iff _).mp sep (e.trans (transitive_repairs keep)).symm

theorem order_test (f : Fin n → Fin n) :
    uses Eq f lineage ↔ ¬∀ i, f i = i := by
  constructor
  · intro h eq
    have bad := h rebuilt (first n) ((original_place f).mpr eq)
    contradiction
  · intro h s t same
    have mixed (k : Fin (n+1)) (e : fitted f rebuilt = fitted f (afloat k)) : False := by
      apply h
      intro i
      exact congrArg Prod.fst (congrFun e i)
    cases s <;> cases t
    · rfl
    · exact False.elim (mixed _ same.symm)
    · exact False.elim (mixed _ same)
    · rfl

theorem exact_collision (f : Fin n → Fin n) :
    (∃ label : Stage n → Bool, separates label ∧ uses Eq f label ∧
      preserves label (fun _ => True)) ↔ ¬∀ i, f i = i := by
  constructor
  · rintro ⟨g,sep,restore,keep⟩ h
    have e := restore rebuilt _ ((original_place f).mpr h)
    exact (separates_iff _).mp sep (e.trans (transitive_repairs keep)).symm
  · exact fun h => ⟨lineage,(continuity n).1,(order_test f).mpr h,(continuity n).2.1⟩

theorem inventory_criterion {f : Fin n → Fin n} (all : allOld f) (s t : Stage n) :
    stock (fitted f s) (fitted f t) ↔ changes s = changes t := by
  have occ (k : Stage n) (p : Fin n × Bool) :
      (∃ i, fitted f k i = p) ↔ plank k p.1 = p := by
    cases k with
    | afloat j =>
      constructor
      · rintro ⟨i,rfl⟩
        rfl
      · exact fun h => ⟨_,h⟩
    | rebuilt =>
      constructor
      · rintro ⟨i,rfl⟩
        rfl
      · intro h
        obtain ⟨i,e⟩ := all p.1
        exact ⟨i,(show fitted f rebuilt i = plank rebuilt p.1 from Prod.ext e rfl).trans h⟩
  constructor
  · intro h
    apply (same_layout s t).mp
    intro i
    exact (occ s (plank t i)).mp ((h _).mpr ((occ t _).mpr rfl))
  · intro e p
    rw [occ,occ,(same_layout s t).mpr e]

def swap (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem exchange :
    allOld swap ∧ ¬(∀ i, swap i = i) ∧ uses Eq swap lineage ∧
    uses stock swap changes ∧
    separates (changes (n := 2)) ∧
    ¬preserves (changes (n := 2)) (fun _ => True) := by
  have onto : allOld swap := by unfold allOld swap; simp +decide
  have miss : ¬∀ i, swap i = i := fun h => (by decide : (1:Fin 2) ≠ 0) (h 0)
  have restore : uses stock swap changes := fun s t => (inventory_criterion onto s t).mp
  have sep := (material (by decide : 0 < 2)).1
  exact ⟨onto,miss,(order_test _).mpr miss,restore,sep,collision sep onto restore⟩

-- A pile keeps an inventory by assigning its planks arbitrary storage positions.
structure Exhibit where
  pieces : Hull 2
  assembled : Bool

def figured (x y : Exhibit) :=
  x.assembled = true ∧ y.assembled = true ∧ stock x.pieces y.pieces

theorem dispersal :
    let original : Exhibit := ⟨fitted swap (first 2),true⟩
    let swapped : Exhibit := ⟨fitted swap rebuilt,true⟩
    let pile : Exhibit := ⟨fitted swap rebuilt,false⟩
    figured swapped original ∧ ¬(swapped.pieces = original.pieces) ∧
    stock pile.pieces original.pieces ∧ ¬figured pile original := by
  have eq := (material_place swap).mpr exchange.1
  exact ⟨⟨rfl,rfl,eq⟩,fun h => exchange.2.1 ((original_place swap).mp h),eq,
    fun h => Bool.false_ne_true h.1⟩

def working (laidUp : Bool) (s : Stage 2) :=
  if time s = 1 then !laidUp else true
def purpose (redirected : Bool) (s : Stage 2) :=
  if time s = 2 then redirected else false
def service (laidUp : Bool) (s : Stage 2) :=
  (lineage s, laidUp && decide (1 ≤ time s))
def mission (redirected : Bool) (s : Stage 2) :=
  (lineage s,purpose redirected s)

theorem histories :
    (∀ s, working false s = true) ∧ working true (after (0 : Fin 2)) = false ∧
    preserves (mission false) (fun _ => True) ∧
    ¬preserves (service true) (fun _ => True) ∧
    preserves (service false) (fun _ => True) ∧
    ¬preserves (mission true) (fun _ => True) ∧
    (∀ b, separates (service b) ∧ separates (mission b) ∧ ¬separates (purpose b)) := by
  refine ⟨by intro s; simp [working],rfl,?_,?_,fun _ _ => rfl,?_,?_⟩
  · intro i _
    have p (a : Stage 2) : purpose false a = false := by
      by_cases h : time a = 2 <;> simp [purpose,h]
    simp [mission,p,before,after,lineage]
  · intro h
    have bad := congrArg Prod.snd (h 0 trivial)
    cases bad
  · intro h
    have bad := congrArg Prod.snd (h 1 trivial)
    cases bad
  · intro b
    refine ⟨(separates_iff _).mpr ?_,(separates_iff _).mpr ?_,
      fun h => (separates_iff _).mp h rfl⟩ <;> simp [service,mission,lineage,last]

-- A stage may host more than one bearer. Equality of bearers remains ordinary equality.
def apart (atStage : Stage n → U → Prop) :=
  ∀ s t, time s = time t → ∀ a, atStage s a → atStage t a → s = t
def shared (atStage : Stage n → U → Prop) (s t : Stage n) :=
  ∃ a, atStage s a ∧ atStage t a

theorem two_names {atStage : Stage n → U → Prop}
    (sep : apart atStage)
    (repairs : shared atStage (first n) (last n))
    (old : shared atStage (first n) rebuilt) :
    ∃ a b, atStage (first n) a ∧ atStage (first n) b ∧ a ≠ b := by
  obtain ⟨a,ha,la⟩ := repairs
  obtain ⟨b,hb,rb⟩ := old
  refine ⟨a,b,ha,hb,?_⟩
  rintro rfl
  have e := sep (last n) rebuilt rfl a la rb
  cases e

def twoShips : Stage 2 → Bool → Prop
  | afloat _, true => True
  | afloat k, false => k.val = 0
  | rebuilt, b => b = false

theorem ambiguous :
    apart twoShips ∧ (∀ k, twoShips (afloat k) true) ∧
    shared twoShips (first 2) (last 2) ∧ shared twoShips (first 2) rebuilt ∧
    ¬shared twoShips (last 2) rebuilt := by
  refine ⟨?_,fun _ => trivial,⟨true,trivial,trivial⟩,⟨false,rfl,rfl⟩,?_⟩
  · intro s t h a l r
    cases s <;> cases t
    · exact congrArg afloat (Fin.ext h)
    · cases a <;> simp [twoShips,time] at * <;> omega
    · cases a <;> simp [twoShips,time] at * <;> omega
    · rfl
  · rintro ⟨a,h,g⟩
    cases a <;> contradiction
end Boundary

/-!
## Related arguments

Can the reason for identifying a city across generations also identify a repaired ship?
-/

namespace Exchange

open Reconstruction Stage
variable {n : Nat} {A B U : Type}

-- The same institution can act through a succession of memberships.
-- Sponsor is an act-specific grant, which may be shared by several vessels.
def joint (sponsor : Stage n → A → Prop) (x y : Stage n) :=
  ∃ a, sponsor x a ∧ sponsor y a
def funded (sponsor : Stage n → A → Prop) :=
  ∀ i, joint sponsor (before i) (after i)
def bySource (sponsor : Stage n → A → Prop) (label : Stage n → U) :=
  ∀ x y, joint sponsor x y → label x = label y

theorem agency {sponsor : Stage n → A → Prop} (cover : funded sponsor)
    {origin : Stage n → U} (same : bySource sponsor origin) :
    preserves origin (fun _ => True) ∧ origin (first n) = origin (last n) := by
  have steps : preserves origin (fun _ => True) :=
    fun i _ => same _ _ (cover i)
  exact ⟨steps,transitive_repairs steps⟩

theorem civic {sponsor : Stage n → A → Prop} (cover : funded sponsor)
    {origin : Stage n → U} (same : bySource sponsor origin) (pos : 0 < n) :
    origin (first n) = origin (last n) ∧
    (∃ _ : Fin n, True) ∧ (∀ i j, plank (first n) i ≠ plank (last n) j) ∧
    ¬ ∀ x y, origin x = origin y → ∃ i j, plank x i = plank y j := by
  have fixed := (agency cover same).2
  have out : ∀ i j, plank (first n) i ≠ plank (last n) j :=
    fun i j h => (reassembly i).2.2 j (h.symm.trans (reassembly i).2.1.symm)
  refine ⟨fixed,⟨⟨0,pos⟩,trivial⟩,out,?_⟩
  intro h
  obtain ⟨i,j,e⟩ := h _ _ fixed
  exact out i j e

theorem imported {sponsor : Stage n → A → Prop} (cover : funded sponsor)
    {idOf : Stage n → U} (rule : bySource sponsor idOf) (sep : separates idOf) :
    ¬ restores idOf :=
  fun h => hobbes sep h (agency cover rule).1

-- Same charter and councillors can be reassembled after an interruption.
-- An unbroken chain of institutional acts requires each link.
def term (live : Fin n → Prop) (label : Fin (n+1) → U) :=
  ∀ i, live i → label i.castSucc = label i.succ

theorem mandate (live : Fin n → Prop) :
    (∀ label : Fin (n+1) → Bool, term live label →
      label ⟨0,by omega⟩ = label ⟨n,by omega⟩) ↔ ∀ i, live i := by
  constructor
  · intro h i
    apply Classical.byContradiction
    intro gap
    have k := h (fun j => cut i (afloat j))
      (fun j e => (cut_step i j).mpr (fun eq => gap (eq ▸ e)))
    simp [cut,changes,i.isLt] at k
  intro all label ok
  let office : Stage n → Bool
    | afloat j => label j
    | rebuilt => false
  exact transitive_repairs (idOf := office) (fun i _ => ok i (all i))

def fleet (_ : Stage n) (_ : Unit) := True

theorem common_city (pos : 0 < n) :
    funded (fleet (n := n)) ∧ bySource fleet (fun _ : Stage n => ()) ∧
    (¬ ∃ label : Stage n → U, separates label ∧ bySource fleet label) ∧
    separates (changes (n := n)) ∧ restores (changes (n := n)) ∧
    separates (lineage (n := n)) ∧ preserves lineage (fun _ : Fin n => True) := by
  refine ⟨fun _ => ⟨(),trivial,trivial⟩,fun _ _ _ => rfl,?_,
    (material pos).1,(material pos).2.1,(continuity n).1,(continuity n).2.1⟩
  rintro ⟨label,sep,copy⟩
  exact (separates_iff _).mp sep (copy _ _ ⟨(),trivial,trivial⟩)

-- Even if the charter and the entire membership list are the same,
-- the permission to count one continuing session may be missing.
def convention (gap : Bool) (_ : Fin 1) := gap = false
def charter (_ : Fin 2) := (true,(fun x : Bool => x))

theorem reconvened :
    charter 0 = charter 1 ∧
    term (convention true) (fun _ => false) ∧
    (∀ l : Fin 2 → Bool, term (convention false) l → l 0 = l 1) ∧
    (∃ l : Fin 2 → Bool, term (convention true) l ∧ l 0 ≠ l 1) := by
  exact ⟨rfl,fun _ _ => rfl,
    (mandate _).mpr (fun _ => rfl),⟨fun i => decide (i.val = 0),fun _ k => Bool.noConfusion k,by decide⟩⟩

def external (pay : Stage n → A → Prop) :=
  ∀ j, ¬ joint pay (afloat j) rebuilt

theorem carries_name (pay : Stage n → A → Prop) (all : funded pay) :
    (∃ label : Stage n → Bool, separates label ∧ bySource pay label) ↔ external pay := by
  constructor
  · rintro ⟨label,sep,principle⟩ j contact
    have firstTo (i : Nat) (h : i ≤ n) :
        label (first n) = label (afloat ⟨i,by omega⟩) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        exact (ih (by omega)).trans (principle _ _ (all ⟨i,h⟩))
    have initial := (firstTo j.val (by omega)).trans (principle _ _ contact)
    exact (separates_iff _).mp sep ((agency all principle).2.symm.trans initial)
  intro outside
  refine ⟨lineage,(continuity n).1,?_⟩
  rintro (j|_) (k|_) ⟨a,h,g⟩
  · rfl
  · exact (outside _ ⟨a,h,g⟩).elim
  · exact (outside _ ⟨a,g,h⟩).elim
  rfl

def loans (s : Stage 2) (a : Bool) :=
  (a = false ∧ s ≠ rebuilt) ∨ (a = true ∧ changes s = 0)

theorem indirect :
    funded loans ∧ ¬ joint loans (last 2) rebuilt ∧
    ¬ ∃ label : Stage 2 → Bool, separates label ∧ bySource loans label := by
  have all : funded loans := fun _ =>
    ⟨false,.inl ⟨rfl,by simp [before]⟩,.inl ⟨rfl,by simp [after]⟩⟩
  refine ⟨all,?_,fun h => (carries_name loans all).mp h 0
    ⟨true,.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩⟩
  simp [joint,loans,last,changes]

def commission (s : Stage n) (a : Bool) := lineage s = a

theorem assigned (n : Nat) :
    funded (commission (n := n)) ∧ bySource commission (lineage (n := n)) ∧
    separates (lineage (n := n)) ∧ ¬ restores (lineage (n := n)) := by
  have all : funded (commission (n := n)) := fun _ => ⟨true,rfl,rfl⟩
  have ok : bySource commission (lineage (n := n)) := by
    rintro _ _ ⟨_,h,k⟩
    exact h.trans k.symm
  exact ⟨all,ok,(continuity n).1,imported all ok (continuity n).1⟩

-- One statute. The opening council enacts it. The final council votes to
-- cancel it. Test a repeal in exercise of the very same authority.
def repeals (city : Fin (n+1) → U) (adopt cancel : Prop) :=
  adopt ∧ cancel ∧ city ⟨0,by omega⟩ = city ⟨n,by omega⟩

theorem enactment (live : Fin n → Prop) (passed revoked : Prop)
    (law : passed) (vote : revoked) :
    (∀ city : Fin (n+1) → Bool, term live city → repeals city passed revoked) ↔
    ∀ i, live i := by
  rw [← mandate]
  exact ⟨fun h city t => (h city t).2.2,fun h city t => ⟨law,vote,h city t⟩⟩

def council (s : Fin 3) := plank (afloat (n := 2) s)
def body (s : Fin 3) := changes (afloat (n := 2) s)

theorem turnover :
    (∀ i j, council 0 i ≠ council 2 j) ∧
    (∀ city : Fin 3 → Bool, term (fun _ => True) city → repeals city True True) ∧
    ¬ repeals body True True ∧
    ¬ repeals (fun _ : Fin 3 => true) True False := by
  exact ⟨(civic (origin := fun _ : Stage 2 => ()) (sponsor := fleet)
      (common_city (U := Bool) (by decide : 0 < 2)).1 (fun _ _ _ => rfl) (by decide)).2.2.1,
    (enactment _ _ _ trivial trivial).mpr (fun _ => trivial),
    fun h => (by decide : body 0 ≠ body 2) h.2.2,fun h => h.2.1⟩

-- On suppression of the assembly we additionally require extinction.
theorem suppression (city : Fin 2 → Bool) (gone : city 0 ≠ city 1) :
    charter 0 = charter 1 ∧ ¬ repeals city True True ∧
    ¬ term (convention false) city := by
  exact ⟨rfl,fun h => gone h.2.2,fun h => gone (reconvened.2.2.1 _ h)⟩

-- Reopening a handoff allows the two histories to be aligned. Without
-- a break in the office, transferring its identity conflicts with restoration.
def identifyByCity (city : Fin (n+1) → Bool) (vessel : Stage n → Bool) :=
  ∀ i j, city i = city j → vessel (afloat i) = vessel (afloat j)

theorem interface (live : Fin n → Prop) :
    (∃ city vessel, term live city ∧ identifyByCity city vessel ∧
      separates vessel ∧ restores vessel) ↔ ¬ ∀ i, live i := by
  constructor
  · rintro ⟨city,vessel,steps,copy,sep,restore⟩ fixed
    have law := (enactment _ _ _ trivial trivial).mpr fixed city steps
    have old := copy _ _ law.2.2
    have reb := restore (first n) rebuilt (fun _ => rfl)
    exact (separates_iff _).mp sep (old.symm.trans reb)
  intro h
  have gap : ∃ i, ¬ live i := Classical.byContradiction fun no =>
    h (fun i => Classical.byContradiction fun absent => no ⟨i,absent⟩)
  obtain ⟨v,sep,restore,ok⟩ := (feasible_iff live).mpr gap
  exact ⟨fun j => v (afloat j),v,ok,fun _ _ eq => eq,sep,restore⟩

end Exchange

end Philosophy.Arguments.ShipOfTheseus
end
