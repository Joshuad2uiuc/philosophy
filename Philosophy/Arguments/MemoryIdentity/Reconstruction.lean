module

public import Std

/-!
# Locke and Reid — Memory and personal identity

Must the general remember his childhood punishment to be the same person as the boy who
suffered it?
-/

@[expose] public section
namespace Philosophy.Arguments.MemoryIdentity

namespace Reconstruction

/- Stages are occasions in a history, not names of persisting subjects.
   The single relation below is a proposed psychological connection.
   It need not already presuppose numerical identity. -/
structure History (S : Type) where
  time : S → Nat
  recalls : S → S → Prop
  backward : ∀ {x y}, recalls x y → time y < time x

variable {S : Type} {h : History S} {x y z : S} {r : S → S → Prop}

structure Admissible (h : History S) (r : S → S → Prop) : Prop where
  same : Equivalence r
  oneAtTime : ∀ {x y}, r x y → h.time x = h.time y → x = y
  sufficient : ∀ {x y}, h.recalls x y → r x y

def Direct (h : History S) (x y : S) := x = y ∨ h.recalls x y ∨ h.recalls y x

def Exact (h : History S) (r : S → S → Prop) :=
  Admissible h r ∧ ∀ x y, h.time y < h.time x → r x y → h.recalls x y

theorem direct_symm (e : Direct h x y) : Direct h y x := by
  rcases e with eq | a | b
  · exact Or.inl eq.symm
  · exact Or.inr (Or.inr a)
  · exact Or.inr (Or.inl b)

theorem direct_earlier (earlier : h.time y < h.time x) (e : Direct h x y) :
    h.recalls x y := by
  rcases e with rfl | a | b
  · exact False.elim (Nat.lt_irrefl _ earlier)
  · exact a
  · exact False.elim (Nat.lt_asymm earlier (h.backward b))

theorem unique_direct (a : Exact h r) : r x y ↔ Direct h x y := by
  constructor
  · intro e
    rcases Nat.lt_trichotomy (h.time y) (h.time x) with lt | eq | gt
    · exact .inr (.inl (a.2 _ _ lt e))
    · exact .inl (a.1.oneAtTime e eq.symm)
    · exact .inr (.inr (a.2 _ _ gt (a.1.same.symm e)))
  · rintro (rfl | l | r')
    · exact a.1.same.refl _
    · exact a.1.sufficient l
    · exact a.1.same.symm (a.1.sufficient r')

/-- Three tests on pairs of psychological connections. They cover a
    chain, two memories of one past, and two past events owned together. -/
structure LocalTests (h : History S) : Prop where
  chain : ∀ {x y z}, h.recalls x y → h.recalls y z → h.recalls x z
  samePast : ∀ {x y z}, h.recalls x y → h.recalls z y → Direct h x z
  sameFuture : ∀ {x y z}, h.recalls y x → h.recalls y z → Direct h x z

theorem direct_trans (t : LocalTests h) (a : Direct h x y) (b : Direct h y z) :
    Direct h x z := by
  rcases a with rfl | xy | yx
  · exact b
  · rcases b with rfl | yz | zy
    · exact .inr (.inl xy)
    · exact .inr (.inl (t.chain xy yz))
    · exact t.samePast xy zy
  · rcases b with rfl | yz | zy
    · exact .inr (.inr yx)
    · exact t.sameFuture yx yz
    · exact .inr (.inr (t.chain zy yx))

theorem exact_iff (h : History S) : (∃ r, Exact h r) ↔ LocalTests h := by
  constructor
  · rintro ⟨r, a⟩
    have refl := a.1.same
    constructor
    · intro x y z xy yz
      exact a.2 _ _ (Nat.lt_trans (h.backward yz) (h.backward xy))
        (refl.trans (a.1.sufficient xy) (a.1.sufficient yz))
    · intro x y z xy zy
      exact (unique_direct a).mp
        (refl.trans (a.1.sufficient xy) (refl.symm (a.1.sufficient zy)))
    · intro x y z yx yz
      exact (unique_direct a).mp
        (refl.trans (refl.symm (a.1.sufficient yx)) (a.1.sufficient yz))
  · intro ok
    refine ⟨Direct h, ⟨⟨fun x => Or.inl rfl, direct_symm, direct_trans ok⟩, ?_,
      fun proof => Or.inr (Or.inl proof)⟩, fun _ _ => direct_earlier⟩
    rintro a b (e | l | r') eq
    · exact e
    · have := h.backward l
      omega
    · have := h.backward r'
      omega

/-- The weakest equivalence that treats recall as sufficient. -/
inductive Linked (h : History S) : S → S → Prop where
  | refl (a : S) : Linked h a a
  | step {a b : S} : h.recalls a b → Linked h a b
  | symm {a b : S} : Linked h a b → Linked h b a
  | trans {a b c : S} : Linked h a b → Linked h b c → Linked h a c

theorem smallest (e : Equivalence r) (s : ∀ a b, h.recalls a b → r a b)
    (l : Linked h x y) : r x y := by
  induction l with
  | refl => exact e.refl _
  | step edge => exact s _ _ edge
  | symm _ i => exact e.symm i
  | trans _ _ i j => exact e.trans i j

theorem forced (a : Admissible h r) (l : Linked h x y) : r x y :=
  smallest a.same (fun _ _ => a.sufficient) l

def Consistent (h : History S) :=
  ∀ {x y}, Linked h x y → h.time x = h.time y → x = y

theorem least (ok : Consistent h) : Admissible h (Linked h) :=
  ⟨⟨.refl, .symm, .trans⟩, ok, .step⟩

theorem feasible (h : History S) : (∃ r, Admissible h r) ↔ Consistent h := by
  constructor
  · rintro ⟨_, a⟩ x y l eq
    exact a.oneAtTime (forced a l) eq
  · intro ok
    exact ⟨_, least ok⟩

theorem forced_iff (ok : Consistent h) :
    (∀ r, Admissible h r → r x y) ↔ Linked h x y :=
  ⟨fun all => all _ (least ok), fun l _ a => forced a l⟩

/- Equal-time clashes determine when a further identification could
   consistently be made. No choice of labels for persons is necessary. -/
def Conflict (h : History S) (x y : S) :=
  ∃ a b, Linked h x a ∧ Linked h y b ∧ h.time a = h.time b ∧ a ≠ b

def UnionOf (h : History S) (x y u : S) := Linked h x u ∨ Linked h y u
def Merged (h : History S) (x y u v : S) :=
  Linked h u v ∨ (UnionOf h x y u ∧ UnionOf h x y v)

theorem transport {u v : S} (hu : UnionOf h x y u) (l : Linked h u v) :
    UnionOf h x y v :=
  hu.imp (fun i => i.trans l) (fun i => i.trans l)

theorem merged_equivalence (h : History S) (x y : S) :
    Equivalence (Merged h x y) := by
  constructor
  · exact fun _ => Or.inl (.refl _)
  · rintro u v (l | ⟨a, b⟩)
    · exact .inl l.symm
    · exact .inr ⟨b, a⟩
  · rintro u v w (l | ⟨a, b⟩) (r | ⟨c, d⟩)
    · exact .inl (l.trans r)
    · exact .inr ⟨transport c l.symm, d⟩
    · exact .inr ⟨a, transport b r⟩
    · exact .inr ⟨a, d⟩

theorem merge_allowed (ok : Consistent h) (clear : ¬ Conflict h x y) :
    Admissible h (Merged h x y) := by
  refine ⟨merged_equivalence _ _ _, ?_, fun e => .inl (.step e)⟩
  rintro u v (l | ⟨a, b⟩) date
  · exact ok l date
  rcases a with a | a <;> rcases b with b | b
  · exact ok (a.symm.trans b) date
  · exact Classical.byContradiction fun ne => clear ⟨u, v, a, b, date, ne⟩
  · exact Classical.byContradiction fun ne =>
      clear ⟨v, u, b, a, date.symm, Ne.symm ne⟩
  · exact ok (a.symm.trans b) date

theorem blocked (a : Admissible h r) (clash : Conflict h x y) : ¬ r x y := by
  obtain ⟨u, v, l, k, eq, ne⟩ := clash
  intro same
  exact ne (a.oneAtTime
    (a.same.trans (a.same.symm (forced a l)) (a.same.trans same (forced a k))) eq)

theorem possible_iff (ok : Consistent h) :
    (∃ r, Admissible h r ∧ r x y) ↔ ¬ Conflict h x y := by
  constructor
  · rintro ⟨_, a, same⟩ clash
    exact blocked a clash same
  · intro safe
    exact ⟨_, merge_allowed ok safe, .inr ⟨.inl (.refl x), .inr (.refl y)⟩⟩

/- Reid. The officer remembers the punishment. The general remembers
   the capture of the standard but has lost every direct link to the boy. -/

inductive Service where | boy | officer | general
open Service

def serviceTime : Service → Nat
  | boy => 0
  | officer => 1
  | general => 2

def reid : History Service where
  time := serviceTime
  recalls x y := serviceTime x = serviceTime y + 1
  backward := by intro x y h; exact h.symm ▸ Nat.lt_succ_self _

theorem reid_consistent : Consistent reid := by
  intro x y _ eq
  cases x <;> cases y <;> first | rfl | cases eq

theorem brave_officer :
    (¬ ∃ r, Exact reid r) ∧ Admissible reid (Linked reid) ∧
    (∀ r, Admissible reid r → r general boy) ∧ ¬ reid.recalls general boy := by
  have path : Linked reid general boy :=
    .trans (.step (b := officer) rfl) (.step rfl)
  refine ⟨?_, least reid_consistent, (forced_iff reid_consistent).mpr path,
    fun h => Nat.noConfusion h (fun e => Nat.noConfusion e)⟩
  intro exactRule
  have chain := ((exact_iff reid).mp exactRule).chain
    (x := general) (y := officer) (z := boy) rfl rfl
  cases chain

/- Locke. The two earlier stages are contemporaneous. Only the prince's
   consciousness transfers. The bodily history continues the cobbler's. -/

inductive Court where | prince | cobbler | awakened
open Court

def transfer : History Court where
  time s := match s with | prince | cobbler => 0 | awakened => 1
  recalls x y := x = awakened ∧ y = prince
  backward := by rintro _ _ ⟨rfl, rfl⟩; exact Nat.zero_lt_succ _

def princely : Court → Bool
  | prince | awakened => true
  | cobbler => false

def princeBody : Court → Bool
  | prince => true
  | cobbler | awakened => false

def inherits (key : Court → Bool) (x y : Court) := key x = key y

theorem personal_assignment : Exact transfer (inherits princely) := by
  refine ⟨⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ?_, ?_⟩, ?_⟩
  · intro x y h t
    cases x <;> cases y <;> simp [transfer, inherits, princely] at h t ⊢
  · rintro _ _ ⟨rfl, rfl⟩
    rfl
  · intro x y date same
    cases x <;> cases y <;> simp [transfer, inherits, princely] at date same ⊢

theorem prince_and_cobbler :
    (∃ r, Admissible transfer r) ∧
    (∀ r, Admissible transfer r → r awakened prince ∧ ¬ r awakened cobbler) ∧
    inherits princeBody awakened cobbler ∧ ¬ inherits princeBody awakened prince ∧
    ¬ Admissible transfer (inherits princeBody) := by
  have link : Linked transfer awakened prince := .step ⟨rfl, rfl⟩
  have conflict : Conflict transfer awakened cobbler :=
    ⟨prince, cobbler, link, .refl _, rfl, fun h => Court.noConfusion h⟩
  exact ⟨⟨_, personal_assignment.1⟩,
    fun _ a => ⟨forced a link, blocked a conflict⟩, rfl, fun h => Bool.noConfusion h,
    fun a => blocked a conflict rfl⟩

/-- The same three labels now index a different experiment: one earlier
    subject and two simultaneous, distinct claimants to its experience. -/
def split : History Court where
  time s := match s with | prince => 0 | cobbler | awakened => 1
  recalls x y := x ≠ prince ∧ y = prince
  backward := by
    rintro x _ ⟨ne, rfl⟩
    cases x with
    | prince => exact False.elim (ne rfl)
    | _ => exact Nat.zero_lt_succ _

theorem branching :
    Linked split cobbler awakened ∧ ¬ ∃ r, Admissible split r := by
  have l : Linked split cobbler prince := .step ⟨fun h => Court.noConfusion h, rfl⟩
  have r : Linked split awakened prince := .step ⟨fun h => Court.noConfusion h, rfl⟩
  have path := l.trans r.symm
  exact ⟨path, fun ok => Court.noConfusion ((feasible split).mp ok path rfl)⟩

/-- On an empty record, the sufficient condition alone leaves open
    whether two nonsimultaneous stages belong to the same subject. -/
def blank : History Nat := ⟨id, fun _ _ => False, fun h => False.elim h⟩

theorem amnesia :
    Admissible blank Eq ∧ Admissible blank (fun _ _ => True) ∧ ¬ Linked blank 1 0 := by
  have separate : Admissible blank Eq :=
    ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun h _ => h, fun h => False.elim h⟩
  exact ⟨separate, ⟨⟨fun _ => True.intro, fun h => h, fun h _ => h⟩,
    fun _ eq => eq, fun _ => True.intro⟩, fun h => Nat.one_ne_zero (forced separate h)⟩

end Reconstruction

end Philosophy.Arguments.MemoryIdentity
end
