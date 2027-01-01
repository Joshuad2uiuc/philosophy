module

public import Philosophy.Arguments.Trolley.Reconstruction

/-!
# Foot and Thomson — The trolley problem

Whether hitting the worker prevents a new danger or neutralizes an independent one can affect
the permission to turn.
-/

@[expose] public section
namespace Philosophy.Arguments.Trolley

namespace Comparison
open Reconstruction

-- All entries concern dangers still active immediately after the first move.
-- Any working route can neutralize its danger in the ordinary rescue.
structure Threat where
  independent : Bool
  impact : Bool
  harmless : Bool
  deriving DecidableEq

def survives (ts : List Threat) (hit : Bool) : Bool :=
  ts.all fun t => t.harmless || (hit && t.impact)

def immediate (ts : List Threat) := ∀ t ∈ ts, t.independent = false
def tractor : Threat := ⟨true,true,false⟩
def returnTrip : Threat := ⟨false,true,false⟩
def release : Threat := ⟨true,false,true⟩
def both : Threat := ⟨true,true,true⟩

theorem works (ts : List Threat) :
    survives ts true = true ↔ ∀ t ∈ ts, t.harmless = true ∨ t.impact = true := by
  simp [survives]

theorem copies (hit : Bool) :
    survives [tractor] hit = survives [returnTrip] hit ∧
    survives [release] hit = survives [] hit ∧
    survives [both] hit = survives [release] hit := by
  cases hit <;> decide
def clear (ts : List Threat) (act present protect : Bool) : Outcome :=
  let hit := act && present
  ⟨hit,hit && !protect,act && survives ts hit⟩

theorem old_loop : clear [returnTrip] = run loop ∧ clear [tractor] = run loop ∧
    clear [release] = run siding ∧ clear [] = run siding := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext a p s <;> cases a <;> cases p <;> cases s <;> rfl

theorem reduce (n : Nat) (ts : List Threat) (w : survives ts true = true) :
    toll n (clear ts true true false) < toll n (clear ts false true false) ↔ 1 < n := by
  simp [clear,toll,w]
inductive Method where
  | turn | push | rescue | instrument
  deriving DecidableEq
abbrev Case := Method × List Threat
def via (c : Case) := survives c.2 true = true
def constituted (m : Method) := m = .turn ∨ m = .rescue
def redirect (c : Case) := c.1 = .turn ∧ via c
def direct (c : Case) := constituted c.1 ∧ via c ∧ immediate c.2
abbrev spur : Case := (.turn,[])
abbrev bent : Case := (.turn,[returnTrip])
abbrev shove : Case := (.push,[tractor])
abbrev secondDanger : Case := (.turn,[tractor])
abbrev lever : Case := (.turn,[release])
abbrev rocks : Case := (.rescue,[])
abbrev gas : Case := (.instrument,[release])

theorem feasible : via spur ∧ via bent ∧ via shove ∧ via secondDanger ∧ via lever ∧
    via rocks ∧ via gas := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem first :
    redirect spur ∧ redirect bent ∧ ¬ redirect shove ∧ redirect secondDanger ∧
    redirect lever ∧ ¬ redirect rocks ∧ ¬ redirect gas := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun h => (nomatch h.1),⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    fun h => (nomatch h.1),fun h => (nomatch h.1)⟩

theorem second :
    direct spur ∧ direct bent ∧ ¬ direct shove ∧ ¬ direct secondDanger ∧
    ¬ direct lever ∧ direct rocks ∧ ¬ direct gas := by
  simp [direct,constituted,via,immediate,
    survives,returnTrip,tractor,release]
def innocent (ts : List Threat) := ∀ t ∈ ts, t.independent = true → t.harmless = true
def revised (c : Case) := constituted c.1 ∧ via c ∧ innocent c.2

theorem third :
    revised spur ∧ revised bent ∧ ¬ revised shove ∧ ¬ revised secondDanger ∧
    revised lever ∧ revised rocks ∧ ¬ revised gas := by
  simp [revised,constituted,via,innocent,survives,returnTrip,tractor,release]

theorem filter_test (ts : List Threat) :
    innocent ts ↔ survives (ts.filter Threat.independent) false = true := by
  simp [innocent,survives]
  grind

theorem obstruction :
    ¬ ∃ f : (Bool → Bool → Bool → Outcome) → Prop, ∀ ts, revised (.turn,ts) ↔ f (clear ts) := by
  rintro ⟨f,h⟩
  have t := (h [returnTrip]).mp third.2.1
  rw [old_loop.1,← old_loop.2.1] at t
  exact third.2.2.2.1 ((h [tractor]).mpr t)

theorem dependence (ts : List Threat) (h : via (.turn,ts)) :
    ¬ revised (.turn,ts) ↔
      ∃ t ∈ ts, t.independent = true ∧ t.impact = true ∧ t.harmless = false := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    refine no ⟨.inl rfl,h,?_⟩
    intro t m e
    rcases (works ts).mp h t m with k | k
    · exact k
    cases u : t.harmless
    · exact (bad ⟨t,m,e,k,u⟩).elim
    rfl
  rintro ⟨t,m,e,_,a⟩ k
  exact Bool.false_ne_true (a.symm.trans (k.2.2 t m e))

theorem mixed :
    revised (.turn,[returnTrip,release]) ∧ ¬ revised (.turn,[returnTrip,tractor]) ∧
    clear [returnTrip,release] = clear [returnTrip,tractor] ∧
    survives [returnTrip,release] false = false := by
  refine ⟨?_,?_,?_,rfl⟩
  · simp [revised,via,constituted,innocent,release,returnTrip,survives]
  · exact (dependence [returnTrip,tractor] rfl).mpr ⟨tractor,by simp,rfl,rfl,rfl⟩
  funext a p s
  cases a <;> cases p <;> cases s <;> rfl
-- If entries concern different possible switch settings, pooling them
-- can change a verdict. Each function gives two independent dangers.
def setting (s t : Bool) : Threat := if s = t then both else tractor
def pair (r : Bool → Threat) := [r false,r true]

theorem conflict :
    (∀ t, ∃ s, (setting s t).harmless = true) ∧
    revised (.turn,pair (fun _ => both)) ∧
    (∀ s, via (.turn,pair (setting s)) ∧ ¬ revised (.turn,pair (setting s))) := by
  refine ⟨fun t => ⟨t,by simp [setting,both]⟩,?_,?_⟩
  · simp [revised,constituted,via,pair,innocent,both,survives]
  intro s
  cases s <;> simp [revised,constituted,via,setting,pair,innocent,tractor,both,survives]
-- The intervention includes all selected movements. A second push,
-- if present, is selected to obtain the collision.
structure Stages where
  plan : Case
  push : Bool
  partialTurn : Bool

def clearsOriginal (p : Stages) (extra : Bool) := !p.partialTurn || extra
def impact (p : Stages) (extra : Bool) := !p.push || extra
def finish (p : Stages) (extra : Bool) :=
  clearsOriginal p extra && survives p.plan.2 (impact p extra)

def assessed (p : Stages) := revised p.plan ∧
  (impact p false = false → clearsOriginal p false = false)
def simple (c : Case) : Stages := ⟨c,false,false⟩
def accelerate : Stages := ⟨bent,true,false⟩
def completeTurn : Stages := ⟨bent,true,true⟩

theorem split :
    (∀ p ∈ [accelerate,completeTurn], p.plan = bent ∧ revised p.plan ∧
      finish p false = false ∧ finish p true = true) ∧
    clearsOriginal accelerate false = true ∧ clearsOriginal completeTurn false = false ∧
    ¬ assessed accelerate ∧ assessed completeTurn := by
  have b := third.2.1
  refine ⟨?_,rfl,rfl,fun h => (by decide : true ≠ false) (h.2 rfl),⟨b,fun _ => rfl⟩⟩
  intro p h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact ⟨rfl,b,rfl,rfl⟩

theorem simple_iff (c : Case) : assessed (simple c) ↔ revised c :=
  ⟨And.left,fun h => ⟨h,fun f => ((by decide : true ≠ false) f).elim⟩⟩

theorem fourth :
    assessed (simple spur) ∧ assessed (simple bent) ∧ ¬ assessed (simple shove) ∧
    ¬ assessed (simple secondDanger) ∧ assessed (simple lever) ∧
    assessed (simple rocks) ∧ ¬ assessed (simple gas) := by
  simp only [simple_iff]
  exact third
end Comparison

end Philosophy.Arguments.Trolley
end
