module

public import Philosophy.Arguments.Bat.Reconstruction

/-!
# Nagel — What is it like to be a bat?

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Bat

/-!
## Alternative premises

Does decoding separately for each ability supply one representation supporting all three?
-/

namespace Alternatives
open Reconstruction Reconstruction.Skill Reconstruction.Pulse
variable {C : Type}

theorem novice_control :
    Decodes physical character (novice recognize) id ∧
    ¬Decodes physical character (novice imagine) id := by
  refine ⟨(decoder_criterion _ _ _ _).mpr
    ⟨fun _ _ h => h,fun e => ⟨_, ability_contrast.2.2.1 e,rfl⟩⟩, ?_⟩
  intro h
  obtain ⟨f,hf,e⟩ := ((decoder_criterion _ _ _ _).mp h).2 shortDelay
  change f = _ at e
  subst f
  rcases hf with h|h
  · exact Skill.noConfusion h
  · exact Mode.noConfusion h

def enables (s : Skill) (c : Feature × Skill) := c.2 = s

theorem distributed :
    (∀ s, Decodes physical character (enables s) Prod.fst) ∧
    ¬Decodes physical character (fun c => ∀ s, enables s c) Prod.fst := by
  refine ⟨fun s => (decoder_criterion _ _ _ _).mpr
    ⟨fun _ _ h => h,fun e => ⟨(character e,s),rfl,rfl⟩⟩, ?_⟩
  intro h
  obtain ⟨_,all,_⟩ := ((decoder_criterion _ _ _ _).mp h).2 shortDelay
  exact Skill.noConfusion ((all remember).symm.trans (all imagine))

def combine (means : C → Feature) (use : Skill → C → Prop) :=
  ∀ a b, means a = means b → ∃ c, means c = means a ∧
    ∀ s, use s a ∨ use s b → use s c

theorem integration {D : Type} (d : Pulse → D) (means : C → Feature)
    (use : Skill → C → Prop) (join : combine means use) :
    Decodes d character (fun c => ∀ s, use s c) means ↔
    ∀ s, Decodes d character (use s) means := by
  constructor
  · rintro ⟨read,good,right⟩ s
    exact ⟨read,fun r => good r s,right⟩
  · intro each
    have h := fun s => (decoder_criterion _ _ _ _).mp (each s)
    apply (decoder_criterion _ _ _ _).mpr
    refine ⟨(h remember).1,?_⟩
    intro e
    obtain ⟨a,ha,ea⟩ := (h remember).2 e
    obtain ⟨b,hb,eb⟩ := (h imagine).2 e
    obtain ⟨c,hc,ec⟩ := (h recognize).2 e
    obtain ⟨ab,eq,skills⟩ := join a b (ea.trans eb.symm)
    obtain ⟨abc,endEq,all⟩ := join ab c (eq.trans (ea.trans ec.symm))
    refine ⟨abc,?_,endEq.trans (eq.trans ea)⟩
    intro s
    cases s with
    | remember => exact all _ (Or.inl (skills _ (Or.inl ha)))
    | imagine => exact all _ (Or.inl (skills _ (Or.inr hb)))
    | recognize => exact all _ (Or.inr hc)

theorem trained_control :
    combine id trained ∧ Decodes physical character (fun f => ∀ s, trained s f) id :=
  ⟨fun a _ _ => ⟨a,rfl,fun _ _ => True.intro⟩, (decoder_criterion _ _ _ _).mpr
    ⟨fun _ _ h => h,fun e => ⟨character e,fun _ => True.intro,rfl⟩⟩⟩
end Alternatives

/-!
## Boundary case

Can comparisons identify felt positions without a known example?
-/

namespace Boundary
open Reconstruction Reconstruction.Mode

def directed (x y : Quality) := (similarity x y, (!x.2 && y.2))

theorem oriented :
    ¬ Uniform id echoQuality similarity (fun _ => False) ∧
    Uniform id echoQuality directed (fun _ => False) := by
  refine ⟨fun h => ?_, (chart_criterion _ _ _ _).mpr ⟨fun _ _ e => congrArg _ e,?_⟩⟩
  · obtain ⟨_,bad⟩ := (calibration _).mp h
    exact bad
  · intro chart h i
    have mode : (chart (echoQuality i)).1 = echo :=
      congrArg (fun t => t.1.1) (h.1 (echoQuality i) (echoQuality i))
    have dir : (!(chart (echoQuality false)).2 && (chart (echoQuality true)).2) = true :=
      congrArg Prod.snd (h.1 (echoQuality false) (echoQuality true))
    simp at dir
    apply Prod.ext mode
    cases i
    · exact dir.1
    · exact dir.2

def forward (x y : Nat) := y - x
def signed (x y : Int) := y - x

theorem translations (c : Nat → Nat) :
    Compatible forward (fun _ => False) c ↔ ∀ n, c n = n + c 0 := by
  constructor
  · intro h n
    have f := h.1 0 n
    have b := h.1 n 0
    unfold forward at f b
    omega
  · intro h
    refine ⟨?_,fun _ bad => bad.elim⟩
    intro x y
    unfold forward
    rw [h x,h y]
    omega

def onto {Q : Type} (c : Q → Q) := ∀ y, ∃ x, c x = y

theorem ray :
    ¬ Uniform id id forward (fun _ => False) ∧
    ∀ c, Compatible forward (fun _ => False) c → (onto c ↔ ∀ n, c n = n) := by
  constructor
  · intro h
    have shift := (translations (fun n => n+1)).mpr (fun _ => rfl)
    exact Nat.noConfusion (((chart_criterion _ _ _ _).mp h).2 _ shift 0)
  · intro c ok
    constructor
    · intro sur n
      obtain ⟨x,hx⟩ := sur 0
      have ex := (translations _).mp ok x
      have en := (translations _).mp ok n
      omega
    · exact fun h n => ⟨n,h n⟩

theorem line :
    ∃ c, Compatible signed (fun _ => False) c ∧ onto c ∧ ∀ n, c n ≠ n :=
  ⟨fun n => n+1,⟨by intro x y; change (y+1)-(x+1) = y-x; omega,fun _ bad => bad.elim⟩,
    fun y => ⟨y-1,by change y-1+1=y; omega⟩,fun n => by change n+1≠n; omega⟩

theorem one_anchor (known : Int → Prop) :
    Uniform id id signed known ↔ ∃ z, known z := by
  rw [chart_criterion]
  constructor
  · intro h
    by_cases yes : ∃ z, known z
    · exact yes
    obtain ⟨c,p,_,m⟩ := line
    exact False.elim (m 0 (h.2 c ⟨p.1,fun z hz => False.elim (yes ⟨z,hz⟩)⟩ 0))
  · rintro ⟨z,hz⟩
    refine ⟨fun _ _ e => e,?_⟩
    intro c ok n
    have d := ok.1 z n
    have e := ok.2 z hz
    unfold signed at d
    change c n = n
    omega

theorem return_to_bat :
    Uniform id echoQuality directed (fun _ => False) ∧
    Decodes id echoQuality (fun _ => True) id ∧
    ¬ Decodes id echoQuality (fun q => human q.1) id ∧
    ¬ Grounded (fun _ : Quality => True) id Prod.fst human := by
  refine ⟨oriented.2,⟨fun r => echoQuality r.val,fun _ => True.intro,fun _ => rfl⟩,?_,?_⟩
  · exact standpoint_barrier (feel := echoQuality) (kind := Prod.fst) (adopts := human)
      (fun _ h => h) false (by decide : echo ≠ vision) id
  · intro h
    exact (by decide : echo ≠ vision) (h (echoQuality true) True.intro)
end Boundary

/-!
## Related arguments

If experience lets us imagine something new, can we now understand what it would be like to
become a bat by degrees?
-/

namespace Exchange
open Reconstruction

-- A local recipe for imagining the next quality may be available to one
-- reader and unavailable to another. The input must already be accessible.
abbrev Recipe := Nat → Prop
inductive Imagine (has : Recipe) : Nat → Prop where
  | base : Imagine has 0
  | next {k : Nat} : Imagine has k → has k → Imagine has (k+1)

theorem steps (has : Recipe) (k : Nat) :
    Imagine has k ↔ ∀ i, i < k → has i := by
  constructor
  · intro h
    induction h with
    | base => intro i hi; omega
    | @next k _ recipe ih =>
      intro i hi
      by_cases e : i = k
      · exact e.symm ▸ recipe
      · exact ih i (by omega)
  intro h
  induction k with
  | zero => exact .base
  | succ k ih =>
    exact .next (ih (fun i hi => h _ (by omega))) (h _ (by omega))

def locallyAvailable (stock : Nat → Recipe) (k : Nat) :=
  ∀ i, i < k → Imagine (stock i) (i+1)
def transport (stock : Nat → Recipe) (k : Nat) :=
  ∀ i, i < k → stock i i → stock 0 i

theorem hand (stock : Nat → Recipe) (k : Nat) (localSteps : locallyAvailable stock k) :
    Imagine (stock 0) k ↔ transport stock k := by
  rw [steps]
  exact ⟨fun h i p _ => h i p,fun h i p => h i p ((steps _ _).mp (localSteps i p) i (by omega))⟩

def stages (j i : Nat) := i ≤ j
def reusable (_ _ : Nat) := True

theorem gradual (k : Nat) (long : 1 < k) :
    locallyAvailable stages k ∧ locallyAvailable reusable k ∧
    Imagine (stages 0) 1 ∧ ¬Imagine (stages 0) k ∧ Imagine (reusable 0) k := by
  refine ⟨fun i _ => (steps _ _).mpr (fun t h => Nat.le_of_lt_succ h),
    fun i _ => (steps _ _).mpr (fun _ _ => trivial),.next .base (Nat.le_refl _),
    ?_,(steps _ _).mpr (fun _ _ => trivial)⟩
  intro h
  exact (by decide : ¬1 ≤ 0) ((steps _ _).mp h 1 long)

def viewpoint (has : Recipe) (k : Nat) : Mode → Prop
  | .vision => True
  | .echo => Imagine has k

theorem access (has : Recipe) (k : Nat) :
    Decodes physical character (vivid (viewpoint has k)) id ↔ Imagine has k := by
  obtain ⟨g,r⟩ := honest_vocabulary (viewpoint has k)
  rw [full_access_iff _ _ g r]
  exact ⟨fun h => h.2 .shortDelay,fun p => ⟨fun _ _ e => e,fun _ => p⟩⟩

theorem first_return :
    locallyAvailable stages 2 ∧
    (∀ d : Pulse → Feature, ¬Decodes d character (vivid (viewpoint (stages 0) 2)) id) ∧
    Decodes physical character (vivid (viewpoint (reusable 0) 2)) id ∧
    ¬Decodes (fun _ : Pulse => Mode.echo) character (vivid (viewpoint (reusable 0) 2)) id := by
  have h := gradual 2 (by decide)
  exact ⟨h.1,standpoint_barrier (feel := character) (honest_vocabulary _).1
    .shortDelay h.2.2.2.1,(access _ _).mpr h.2.2.2.2,coarse_fails _ _⟩

open Mode RangeBand Pulse
abbrev Pool := Mode → Nat → Prop
def endpoints (sense : Mode) : Pool := fun m n => m = sense ∧ (n = 0 ∨ n = 4)
def once (stock : Pool) : Pool := fun m n =>
  ∃ i j, stock m i ∧ stock m j ∧ i+j = n+n

inductive iter (stock : Pool) : Pool where
  | seen {m n} : stock m n → iter stock m n
  | mid {m i j n} : iter stock m i → iter stock m j → i+j = n+n → iter stock m n

theorem interpolation (m : Mode) :
    ¬endpoints m m 2 ∧ once (endpoints m) m 2 ∧
    ¬once (endpoints m) m 1 ∧ iter (endpoints m) m 1 ∧
    once (fun t k => t = m ∧ (k = 0 ∨ k = 2)) m 1 := by
  have l : iter (endpoints m) m 0 := .seen ⟨rfl,Or.inl rfl⟩
  have r : iter (endpoints m) m 4 := .seen ⟨rfl,Or.inr rfl⟩
  have middle : iter (endpoints m) m 2 := .mid l r rfl
  refine ⟨by simp [endpoints],⟨0,4,⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩,rfl⟩,?_,
    .mid l middle rfl,⟨0,2,⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩,rfl⟩⟩
  rintro ⟨i,j,⟨_,a⟩,⟨_,b⟩,h⟩
  omega

theorem bounds (stock : Pool) (sense : Mode) (lo hi : Nat)
    (h : ∀ m n, stock m n → m = sense ∧ lo ≤ n ∧ n ≤ hi)
    (m : Mode) (n : Nat) (p : iter stock m n) : m = sense ∧ lo ≤ n ∧ n ≤ hi := by
  induction p with
  | seen i => exact h _ _ i
  | mid _ _ _ i j => exact ⟨i.1,by omega,by omega⟩

theorem boundary :
    ¬iter (endpoints vision) echo 2 ∧ ¬iter (endpoints echo) echo 5 ∧
    iter (endpoints vision) vision 1 := by
  have h (s : Mode) := bounds (endpoints s) s 0 4 (by
    rintro m n ⟨hm,hn⟩; exact ⟨hm,by omega,by omega⟩)
  exact ⟨fun p => (by decide : echo ≠ vision) (h _ _ _ p).1,
    fun p => (by decide : ¬5 ≤ 4) (h _ _ _ p).2.2,(interpolation vision).2.2.2.1⟩

def position : RangeBand → Nat
  | near => 2
  | far => 1
def covers (r : Pool) (f : Feature) := r f.1 (position f.2)
def modality (r : Pool) (m : Mode) := ∃ i, r m i

theorem refined (r : Pool) :
    Grounded (covers r) id Prod.fst (modality r) ∧
    (Decodes physical character (covers r) id ↔ r echo 2 ∧ r echo 1) := by
  refine ⟨fun f p => ⟨position f.2,p⟩,?_⟩
  rw [decoder_criterion]
  constructor
  · intro h
    have p (e : Pulse) : covers r (character e) := by
      obtain ⟨f,hf,equal⟩ := h.2 e
      change f = character e at equal
      exact equal ▸ hf
    exact ⟨p shortDelay,p longDelay⟩
  · intro h
    refine ⟨fun _ _ p => p,fun e => ⟨character e,?_,rfl⟩⟩
    cases e
    · exact h.1
    · exact h.2

theorem revised :
    let one := once (endpoints echo)
    let many := iter (endpoints echo)
    modality one echo ∧ ¬Rich (covers one) id Prod.fst (modality one) ∧
    ¬Decodes physical character (covers one) id ∧
    Decodes physical character (covers many) id ∧
    ¬Decodes physical character (covers (iter (endpoints vision))) id := by
  intro one many
  have h := interpolation echo
  have a : modality one echo := ⟨2,h.2.1⟩
  refine ⟨a,?_,fun d => h.2.2.1 (((refined _).2.mp d).2),
    (refined _).2.mpr ⟨?_,h.2.2.2.1⟩,fun d => boundary.1 (((refined _).2.mp d).1)⟩
  · intro rich
    obtain ⟨f,p,e⟩ := rich (echo,far) a
    change f = (echo,far) at e
    subst f
    exact h.2.2.1 p
  exact .mid (i := 0) (j := 4) (.seen ⟨rfl,Or.inl rfl⟩) (.seen ⟨rfl,Or.inr rfl⟩) rfl

-- Two possible lessons on the very same signals.
def changeBand : RangeBand → RangeBand
  | near => far
  | far => near
def lesson (swap : Bool) (p : Pulse) : Feature :=
  (echo, if swap then changeBand (distance p) else distance p)
def identified (r : Pool) (anchored : Prop) :=
  ∃ read : Report physical → Feature,
    (∀ u, covers r (read u)) ∧
    ∀ swap, (anchored → lesson swap shortDelay = character shortDelay) →
      ∀ p, read (issued physical p) = lesson swap p

theorem lessons (r : Pool) (swap : Bool) :
    Decodes physical (lesson swap) (covers r) id ↔ Decodes physical character (covers r) id := by
  rw [(refined r).2, decoder_criterion]
  constructor
  · intro h
    have a (e : Pulse) : covers r (lesson swap e) := by
      obtain ⟨f,p,equal⟩ := h.2 e
      change f = lesson swap e at equal
      exact equal ▸ p
    cases swap
    · exact ⟨a shortDelay,a longDelay⟩
    exact ⟨a longDelay,a shortDelay⟩
  intro h
  refine ⟨?_,fun p => ⟨lesson swap p,?_,rfl⟩⟩
  · intro x y e
    have eq : distance x = distance y := congrArg Prod.snd e
    unfold lesson
    rw [eq]
  cases swap <;> cases p <;> first | exact h.1 | exact h.2

theorem orientation (r : Pool) (anchored : Prop) :
    identified r anchored ↔ Decodes physical character (covers r) id ∧ anchored := by
  constructor
  · rintro ⟨read,ok,answer⟩
    refine ⟨(lessons _ false).mp ⟨read,ok,answer false (fun _ => rfl)⟩,?_⟩
    apply Classical.byContradiction
    intro no
    have a := answer false (fun _ => rfl) shortDelay
    have b := answer true (fun p => (no p).elim) shortDelay
    exact (by decide : near ≠ far) (congrArg Prod.snd (a.symm.trans b))
  rintro ⟨⟨read,ok,answer⟩,anchor⟩
  refine ⟨read,ok,?_⟩
  intro swap eq p
  cases swap
  · exact answer p
  exact False.elim ((by decide : far ≠ near) (congrArg Prod.snd (eq anchor)))

def abilitySet (stock : Pool) : Skill → Feature → Prop
  | .remember => covers stock
  | .imagine => covers (iter stock)
  | .recognize => fun _ => True

theorem anonymous :
    let r := iter (endpoints echo)
    (∀ s, Decodes physical (lesson s) (covers r) id) ∧
    ¬identified r False ∧ identified r True ∧
    ¬identified (once (endpoints echo)) True ∧
    ¬ability (abilitySet (endpoints echo)) (character shortDelay) := by
  intro r
  obtain ⟨_,_,one,many,_⟩ := revised
  exact ⟨fun s => (lessons _ _).mpr many,
    fun a => ((orientation _ _).mp a).2, (orientation _ _).mpr ⟨many,trivial⟩,
    fun a => one ((orientation _ _).mp a).1, fun a => (interpolation echo).1 (a .remember)⟩

theorem exact_return {D : Type} (d : Pulse → D) (r : Pool) :
    Decodes d character (covers r) id ↔
      d shortDelay ≠ d longDelay ∧ r echo 2 ∧ r echo 1 := by
  constructor
  · intro h
    obtain ⟨det,rep⟩ := (decoder_criterion _ _ _ _).mp h
    refine ⟨fun e => (by decide : near ≠ far) (congrArg Prod.snd (det _ _ e)),
      (refined r).2.mp ((decoder_criterion _ _ _ _).mpr ⟨fun _ _ e => e,rep⟩)⟩
  rintro ⟨ne,p⟩
  refine (decoder_criterion _ _ _ _).mpr ⟨?_,
    ((decoder_criterion _ _ _ _).mp ((refined r).2.mpr p)).2⟩
  intro x y e
  cases x <;> cases y
  · rfl
  · exact (ne e).elim
  · exact (ne e.symm).elim
  rfl

end Exchange

end Philosophy.Arguments.Bat
end
