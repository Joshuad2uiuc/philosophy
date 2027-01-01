module

public import Init

/-!
# Winning on a tree and guaranteeing an outcome in a strategic game

The tree clauses follow van Benthem and Klein, *Logics for Analyzing Games*, §2.4.
For one simultaneous move we use the coalition modality in Turrini and Ågotnes,
*Reasoning About Power in Games*, §2.2, with α-effectivity as in Goranko,
Jamroga and Turrini (2011), Definition 6. The routes and pumps are illustrations.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Games

inductive Player where
  | courier
  | guard
  deriving DecidableEq

/-- Finite binary trees with perfect information. Either player can move twice in a row. -/
inductive Tree (Outcome : Type) where
  | stop (value : Outcome)
  | turn (mover : Player) (left right : Tree Outcome)

variable {Outcome : Type}

/-- A diamond on one's own turn and a box on the other player's turn.
A choice below an opponent's move may depend on which branch was taken. -/
def Forces (player : Player) (goal : Outcome → Prop) : Tree Outcome → Prop
  | .stop value => goal value
  | .turn mover left right =>
    if mover = player then Forces player goal left ∨ Forces player goal right
    else Forces player goal left ∧ Forces player goal right

/-- Determinacy with complementary, decidable terminal goals. We keep the winning
side in each disjunct, together with a refutation of the other side's guarantee. -/
theorem determined (p : Outcome → Prop) [DecidablePred p] (t : Tree Outcome) :
    let c := Forces .courier p t
    let g := Forces .guard (fun x => ¬ p x) t
    (c ∧ ¬ g) ∨ (g ∧ ¬ c) := by
  induction t with
  | stop x =>
    by_cases h : p x
    · exact .inl ⟨h, fun n => n h⟩
    · exact .inr ⟨h, h⟩
  | turn who l r ihl ihr =>
    cases who <;> simp only [Forces, ↓reduceIte]
    · rcases ihl with ⟨w, n⟩ | ⟨g, u⟩
      · exact .inl ⟨.inl w, fun h => n h.1⟩
      rcases ihr with ⟨v, m⟩ | ⟨f, t⟩
      · exact .inl ⟨.inr v, fun h => m h.2⟩
      · exact .inr ⟨⟨g, f⟩, fun h => h.elim u t⟩
    · rcases ihl with ⟨w, n⟩ | ⟨g, u⟩
      · rcases ihr with ⟨v, m⟩ | ⟨f, t⟩
        · exact .inl ⟨⟨w, v⟩, fun h => h.elim n m⟩
        · exact .inr ⟨.inr f, fun h => t h.2⟩
      · exact .inr ⟨.inl g, fun h => u h.1⟩

/-- The guard blocks one road and the courier takes one road.
The leaf records whether the courier gets through. -/
def roads (first : Player) : Tree Bool :=
  let second := match first with
    | .courier => Player.guard
    | .guard => Player.courier
  .turn first (.turn second (.stop false) (.stop true))
    (.turn second (.stop true) (.stop false))

/-- The responding player can always arrange a mismatch or a match, as needed. -/
theorem roads_order :
    Forces .courier (· = true) (roads .guard) ∧
    ¬ Forces .courier (· = true) (roads .courier) ∧
    Forces .guard (· = false) (roads .courier) := by
  simp [roads, Forces]

/-- Draws break the inference from failure of one guarantee to the other's success.
Each side may insist on a draw in place of a loss. -/
def veto : Tree (Option Player) :=
  .turn .courier
    (.turn .guard (.stop (some .courier)) (.stop none))
    (.turn .guard (.stop none) (.stop (some .guard)))

theorem neither_forces_victory :
    ¬ Forces .courier (· = some .courier) veto ∧
    ¬ Forces .guard (· = some .guard) veto ∧
    Forces .courier (· ≠ some .guard) veto ∧
    Forces .guard (· ≠ some .courier) veto := by
  simp [veto, Forces]

section Simultaneous

variable {Agent : Type} {Move : Agent → Type}

/-- A pure action for every agent. Its restriction to the coalition is the commitment.
We consider game forms with a nonempty set of profiles. -/
abbrev Profile (actions : Agent → Type) := (i : Agent) → actions i

/-- Every completion of one coalition choice must achieve the goal.
The actions outside the coalition in the witness are immaterial. -/
def Can (play : Profile Move → Outcome) (team : Agent → Prop) (goal : Outcome → Prop) : Prop :=
  ∃ plan : Profile Move, ∀ actual : Profile Move,
    (∀ i, team i → actual i = plan i) → goal (play actual)

/-- Disjoint coalitions can merge their choices. Only membership of the first
coalition needs to be decidable to construct this particular merged profile. -/
theorem superadditivity {play : Profile Move → Outcome}
    {c d : Agent → Prop} [DecidablePred c] {p q : Outcome → Prop}
    (apart : ∀ i, c i → d i → False) (hp : Can play c p) (hq : Can play d q) :
    Can play (fun i => c i ∨ d i) (fun x => p x ∧ q x) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨fun i => if c i then a i else b i, fun actual agrees => ?_⟩
  constructor
  · apply ha actual
    intro i hi
    exact (agrees i (.inl hi)).trans (ite_eq_left hi)
  · apply hb actual
    intro i hi
    exact (agrees i (.inr hi)).trans (ite_eq_right (fun h => apart i h hi))

end Simultaneous

inductive Operator where
  | north
  | south
  | selector
  | backup
  deriving DecidableEq

/-- A pump needs its local starter and a power source. The selector directs
main power to one pump. The backup can supply both. -/
def pumps (a : Operator → Bool) : Bool × Bool :=
  (a .north && (a .selector || a .backup), a .south && (!a .selector || a .backup))

def northCrew (i : Operator) : Prop := i = .north ∨ i = .selector

def southCrew (source : Operator) (i : Operator) : Prop := i = .south ∨ i = source

theorem north_power : Can pumps northCrew (fun x => x.1 = true) := by
  refine ⟨fun _ => true, fun a h => ?_⟩
  simp [pumps, h .north (.inl rfl), h .selector (.inr rfl)]

theorem independent_crews :
    Can pumps (fun i => northCrew i ∨ southCrew .backup i)
      (fun x => x.1 = true ∧ x.2 = true) := by
  letI : DecidablePred northCrew := fun i => by unfold northCrew; infer_instance
  apply superadditivity _ north_power
  · refine ⟨fun _ => true, fun a h => ?_⟩
    simp [pumps, h .south (.inl rfl), h .backup (.inr rfl)]
  · intro i
    cases i <;> simp [northCrew, southCrew]

/-- Both pumps can in fact run. The overlapping teams lack the power to
guarantee that outcome because an outsider may leave backup power off. -/
theorem shared_selector :
    Can pumps northCrew (fun x => x.1 = true) ∧
    Can pumps (southCrew .selector) (fun x => x.2 = true) ∧
    ¬ Can pumps (fun i => northCrew i ∨ southCrew .selector i)
      (fun x => x.1 = true ∧ x.2 = true) := by
  refine ⟨north_power, ?_, ?_⟩
  · refine ⟨fun i => decide (i = Operator.south), fun a h => ?_⟩
    simp [pumps, h .south (.inl rfl), h .selector (.inr rfl)]
  · rintro ⟨plan, wins⟩
    let off : Operator → Bool := fun i => if i = .backup then false else plan i
    have eq : ∀ i, northCrew i ∨ southCrew .selector i → off i = plan i := by
      intro i
      cases i <;> simp [northCrew, southCrew, off]
    have both := wins off eq
    cases hs : plan .selector <;> simp [pumps, off, hs] at both

end Philosophy.Logic.Studies.Games
