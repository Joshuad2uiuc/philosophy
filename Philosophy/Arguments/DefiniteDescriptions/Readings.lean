module

public import Philosophy.Arguments.DefiniteDescriptions.Reconstruction

/-!
# Russell — Definite descriptions

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.DefiniteDescriptions

/-!
## Alternative premises

Does agreement among all successful contextual restrictions settle a definite description?
-/

namespace Alternatives
open Reconstruction
variable {D : Type}
def restrict (F C : D → Prop) (x : D) := F x ∧ C x
def Consensus (F G : D → Prop) :=
  ∀ C, unique (restrict F C) → presuppose (restrict F C) G = some true

theorem consensus_test (F G : D → Prop) :
    Consensus F G ↔ ∀ x, F x → G x := by
  constructor
  · intro h x hx
    have s : sole (restrict F (fun t => t = x)) x :=
      ⟨⟨hx,rfl⟩,fun _ p => p.2⟩
    exact (substitute s G).mp ((partial_read _ _).1.mp (h _ ⟨x,s⟩))
  rintro h C ⟨x,u⟩
  exact (partial_read _ _).1.mpr ⟨x,u,h x u.1.1⟩

def tables (_ : Bool) := True

theorem two_tables :
    Consensus tables tables ∧ presuppose tables tables = none ∧
    ¬ Consensus tables (fun x => x = true) ∧
    presuppose (restrict tables (fun _ => False)) tables = none := by
  refine ⟨(consensus_test _ _).mpr (fun _ h => h), (partial_read _ _).2.2.mpr ?_,
    fun h => Bool.noConfusion ((consensus_test _ _).mp h false trivial),
    (partial_read _ _).2.2.mpr ?_⟩
  · rintro ⟨x,_,s⟩
    exact Bool.noConfusion ((s false trivial).trans (s true trivial).symm)
  rintro ⟨_,⟨_,impossible⟩,_⟩
  exact impossible

theorem empty_consensus (G : D → Prop) :
    Consensus (fun _ => False) G ∧ Consensus (fun _ => False) (fun x => ¬ G x) :=
  ⟨(consensus_test _ _).mpr (fun _ h => h.elim),
   (consensus_test _ _).mpr (fun _ h => h.elim)⟩

theorem contextual_repair (F G : D → Prop) (C : (D → Prop) → Prop) :
    (∀ c, C c → presuppose (restrict F c) G = some true) ↔
    (∀ c, C c → unique (restrict F c)) ∧
    (∀ x, F x → (∃ c, C c ∧ c x) → G x) := by
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨x,u,_⟩ := (partial_read _ _).1.mp (h c hc)
      exact ⟨x,u⟩
    rintro x fx ⟨c,hc,cx⟩
    obtain ⟨y,u,gy⟩ := (partial_read _ _).1.mp (h c hc)
    exact (u.2 x ⟨fx,cx⟩).symm ▸ gy
  rintro ⟨u,g⟩ c hc
  obtain ⟨x,s⟩ := u c hc
  exact (partial_read _ _).1.mpr ⟨x,s,g x s.1.1 ⟨c,hc,s.1.2⟩⟩
end Alternatives

/-!
## Boundary case

Can the predicate itself resolve an ambiguous description?
-/

namespace Boundary
open Reconstruction
variable {D : Type}

def both (f g : D → Prop) (x : D) := f x ∧ g x

theorem delay (f g p : D → Prop) (a : D) (hf : ¬unique f) (ha : sole (both f g) a) :
    presuppose f p = none ∧ ¬theF f p ∧ ¬theF f (fun x => ¬p x) ∧
    (theF (both f g) p ↔ p a) :=
  ⟨(partial_read f p).2.2.mpr hf, fails hf p, fails hf _, substitute ha p⟩

def near (x : Fin 3) := x ≠ 2
def lit (x : Fin 3) := x ≠ 0

theorem cues : ¬unique near ∧ ¬unique lit ∧ sole (both near lit) 1 := by
  unfold unique sole both near lit
  simp +decide

theorem contrast :
    presuppose near lit = none ∧ ¬theF near lit ∧ theF (both near lit) lit ∧
    ¬theF near (fun x => ¬lit x) ∧ theF (both near (fun x => ¬lit x)) (fun x => ¬lit x) := by
  have h := delay near lit lit 1 cues.1 cues.2.2
  refine ⟨h.1,h.2.1,h.2.2.2.mpr (by unfold lit; decide),h.2.2.1,?_⟩
  unfold theF sole both near lit
  simp +decide
theorem same_cue (f g p : D → Prop) :
    ¬ (theF (both f g) p ∧ theF (both f g) (fun x => ¬ p x)) := by
  rintro ⟨⟨x,h,hp⟩,⟨y,k,n⟩⟩
  exact n ((h.2 y k.1).symm ▸ hp)

theorem intended (f g : D → Prop) (target : D) (h : f target)
    (u : unique (both f g)) :
    sole (both f g) target ↔ g target := by
  obtain ⟨x,_,e⟩ := u
  exact ⟨fun s => s.1.2,fun t => ⟨⟨h,t⟩,fun y k => (e y k).trans (e target ⟨h,t⟩).symm⟩⟩
theorem mistaken :
    presuppose (both near (fun x => x = 0)) lit = some false ∧
    ¬theF near lit ∧ presuppose near (fun _ => True) = none ∧
    presuppose (fun _ : Fin 3 => False) lit = none ∧
    ¬theF (fun _ : Fin 3 => False) lit := by
  have no : ¬unique (fun _ : Fin 3 => False) := fun ⟨_,h⟩ => h.1
  refine ⟨(partial_read _ _).2.1.mpr ?_, contrast.2.1,
    (partial_read _ _).2.2.mpr cues.1,(partial_read _ _).2.2.mpr no,fails no lit⟩
  exact ⟨0,⟨⟨by unfold near; decide,rfl⟩,fun _ h => h.2⟩,fun h => h rfl⟩
end Boundary

/-!
## Related arguments

Does a denial about the man meant amount to denying that the man who satisfies the description
is happy?
-/

namespace Exchange
open Reconstruction
variable {D W K : Type}
def matchesBoth (F G : D → Prop) (a : D) :=
  (theF F G ↔ G a) ∧ (theF F (fun x => ¬ G x) ↔ ¬ G a)
theorem address (F G : D → Prop) (a : D) :
    matchesBoth F G a ↔ ∃ b, sole F b ∧ (G b ↔ G a) := by
  constructor
  · intro h
    have eq : ¬ theF F G ↔ theF F (fun x => ¬G x) :=
      (not_congr h.1).trans h.2.symm
    obtain ⟨b,s⟩ := (negation_scopes _ _).mp eq
    exact ⟨b,s,(substitute s G).symm.trans h.1⟩
  · rintro ⟨b,s,e⟩
    exact ⟨(substitute s G).trans e,(substitute s _).trans (not_congr e)⟩

def restrict (F C : D → Prop) := fun x => F x ∧ C x
theorem no_drinker (F : D → Prop) (empty : ∀ x, ¬F x) (G : D → Prop) (a : D) (C : D → Prop) :
    ¬theF (restrict F C) G ∧ ¬theF (restrict F C) (fun x => ¬G x) ∧
    presuppose (restrict F C) G = none ∧ ¬matchesBoth (restrict F C) G a := by
  have miss : ¬unique (restrict F C) := fun ⟨x,h⟩ => empty x h.1.1
  exact ⟨fails miss _, fails miss _,(partial_read _ _).2.2.mpr miss,
    fun h => by obtain ⟨x,s,_⟩ := (address _ _ _).mp h; exact miss ⟨x,s⟩⟩

theorem targeted (F : D → Prop) (a : D) :
    (∃ C, ∀ G, matchesBoth (restrict F C) G a) ↔ F a := by
  constructor
  · rintro ⟨C,h⟩
    exact ((characterization _ a).mp (fun G => (h G).1)).1.1
  · intro e
    exact ⟨fun x => x = a,fun G => (address _ _ _).mpr
      ⟨a,⟨⟨e,rfl⟩,fun _ h => h.2⟩,Iff.rfl⟩⟩
def serves (F : W → D → Prop) (a : W → D) (G : K → W → D → Prop) (C : D → Prop) :=
  ∀ w k, matchesBoth (restrict (F w) C) (G k w) (a w)
def feasible (F : W → D → Prop) (b : W → D) :=
  (∀ w, F w (b w)) ∧ ∀ w v, F w (b v) → b v = b w

theorem uniform (k₀ : K) (F : W → D → Prop) (a : W → D) (G : K → W → D → Prop) :
    (∃ C, serves F a G C) ↔
    ∃ b, feasible F b ∧ ∀ w k, G k w (b w) ↔ G k w (a w) := by
  constructor
  · rintro ⟨C,h⟩
    have u : ∀ w, unique (restrict (F w) C) := by
      intro w
      obtain ⟨x,s,_⟩ := (address _ _ _).mp (h w k₀)
      exact ⟨x,s⟩
    let b := fun w => Classical.choose (u w)
    have s : ∀ w, sole (restrict (F w) C) (b w) := fun w => Classical.choose_spec (u w)
    exact ⟨b,⟨fun w => (s w).1.1,fun w v r => (s w).2 _ ⟨r,(s v).1.2⟩⟩,
      fun w k => (substitute (s w) _).symm.trans (h w k).1⟩
  · rintro ⟨b,p,g⟩
    refine ⟨fun x => ∃ w, b w = x,fun w k => (address _ _ _).mpr
      ⟨b w,⟨⟨p.1 w,w,rfl⟩,?_⟩,g w k⟩⟩
    rintro _ ⟨r,v,rfl⟩
    exact p.2 w v r

theorem all_predicates (F : W → D → Prop) (a : W → D) :
    (∃ C, serves F a (fun (G : D → Prop) _ => G) C) ↔ feasible F a := by
  rw [uniform (fun _ => True)]
  constructor
  · rintro ⟨b,p,h⟩
    have eq : b = a := funext fun w => (h w (fun x => x = a w)).mpr rfl
    exact eq ▸ p
  exact fun p => ⟨a,p,fun _ _ => Iff.rfl⟩

def champagne (x : Bool) := x = false
def happy (x : Bool) := x = true
theorem party :
    sole champagne false ∧
    ¬theF champagne happy ∧ theF champagne (fun x => ¬happy x) ∧
    happy true ∧ ¬champagne true ∧
    (∀ x, (¬champagne x ∧ happy x) ↔ x = true) ∧
    (∀ x, (champagne x ∧ ¬happy x) ↔ x = false) ∧
    ¬∃ C, matchesBoth (restrict champagne C) happy true := by
  have s : sole champagne false := ⟨rfl,fun _ => id⟩
  refine ⟨s,fun h => ?_,⟨false,s,fun h => by cases h⟩,rfl,
    (fun h => by cases h),?_,?_,?_⟩
  · cases (substitute s happy).mp h
  · intro x; cases x <;> simp [champagne,happy]
  · intro x; cases x <;> simp [champagne,happy]
  · rintro ⟨C,h⟩
    obtain ⟨x,p,q⟩ := h.1.mpr rfl
    cases (show x = false from p.1.1).symm.trans (show x = true from q)

theorem accidental :
    matchesBoth champagne (fun _ => True) true ∧
    matchesBoth champagne (fun _ => False) true ∧
    ¬matchesBoth champagne happy true := by
  have s : sole champagne false := ⟨rfl,fun _ => id⟩
  refine ⟨(address _ _ _).mpr ⟨false,s,Iff.rfl⟩,(address _ _ _).mpr ⟨false,s,Iff.rfl⟩,?_⟩
  exact fun h => party.2.1 (h.1.mpr rfl)

def every (_ _ : Bool) : Prop := True
theorem switching :
    (∀ w, ∃ C, ∀ G, matchesBoth (restrict (every w) C) G w) ∧
    ¬ (∃ C, serves every id (fun (G : Bool → Prop) _ => G) C) ∧
    (∃ C, serves every id (fun (k : Bool) _ _ => k = true) C) ∧
    (∃ C, serves every (fun _ => true) (fun (G : Bool → Prop) _ => G) C) := by
  refine ⟨fun w => (targeted _ w).mpr trivial,?_,?_,?_⟩
  · intro h
    cases (show true = false from ((all_predicates _ _).mp h).2 false true trivial)
  · exact (uniform true _ _ _).mpr ⟨fun _ => true,
      ⟨fun _ => trivial,fun _ _ _ => rfl⟩,fun _ _ => Iff.rfl⟩
  exact (all_predicates _ _).mpr ⟨fun _ => trivial,fun _ _ _ => rfl⟩
end Exchange

end Philosophy.Arguments.DefiniteDescriptions
end
