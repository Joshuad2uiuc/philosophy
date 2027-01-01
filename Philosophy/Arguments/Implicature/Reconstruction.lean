module

public import Std

/-!
# Grice — Conversational implicature

When an editor says she read some reports, what entitles a listener to infer that she left one
unread?
-/

@[expose] public section
namespace Philosophy.Arguments.Implicature

/-! A pointed information state for the speaker. The hearer can know
which questions the speaker can settle without knowing the answers. -/
namespace Reconstruction

abbrev Claim (W : Type) := W → Prop
abbrev Menu (W : Type) := Claim W → Prop
variable {W : Type} {p q r e : Claim W} {a d : Menu W} {w : W}

def Entails (p q : Claim W) : Prop := ∀ x, p x → q x
def deny (p : Claim W) : Claim W := fun x => ¬ p x
def stronger (q p : Claim W) : Prop := Entails q p ∧ ¬ Entails p q
def K (e p : Claim W) : Prop := ∀ x, e x → p x
def Decides (e p : Claim W) : Prop := K e p ∨ K e (deny p)

/-- A stronger answer counts as a competitor only if relevant and available.
    Quantity asks for a maximal supported answer, not a greatest one. -/
def Answer (a : Menu W) (p e : Claim W) : Prop :=
  K e p ∧ ∀ q, a q → K e q → Entails q p → Entails p q

theorem primary (say : Answer a p e) (live : a q) (s : stronger q p) :
    ¬ K e q := fun h => s.2 (say.2 q live h s.1)

theorem strengthening (say : Answer a p e) (live : a q) (s : stronger q p) :
    K e (deny q) ↔ Decides e q := by
  constructor
  · exact fun h => .inr h
  · exact fun h => h.resolve_left (primary say live s)

theorem no_truth_without_accuracy (say : Answer a p e) (live : a q)
    (s : stronger q p) (competent : Decides e q) (accurate : e w) : ¬ q w :=
  (strengthening say live s).mpr competent w accurate

theorem reverse_scale (s : stronger q p) : stronger (deny p) (deny q) := by
  refine ⟨fun x hn hq => hn (s.1 x hq), ?_⟩
  intro h
  apply s.2
  intro x hp
  exact Classical.byContradiction (fun hn => h x hn hp)

/-- More than one strict alternative can block strengthening.
    If q or r must hold, knowing ¬q would make r assertible. -/
theorem competing (say : Answer a p e) (live : a r) (s : stronger r p)
    (cover : ∀ x, p x → q x ∨ r x) : ¬ K e (deny q) := by
  intro k
  apply primary say live s
  exact fun x h => (cover x (say.1 x h)).resolve_left (k x h)

/-! Inverse problem. Is w a possible actual world on hearing p,
    given a list of questions d known to be settled for the speaker? -/

def Heard (a d : Menu W) (p : Claim W) (w : W) : Prop :=
  ∃ e, e w ∧ Answer a p e ∧ ∀ q, d q → Decides e q

def Cell (p : Claim W) (d : Menu W) (w : W) : Claim W :=
  fun x => p x ∧ ∀ q, d q → (q x ↔ q w)

theorem subset_cell (h : e w) (say : Answer a p e)
    (dec : ∀ q, d q → Decides e q) : Entails e (Cell p d w) := by
  intro x hx
  refine ⟨say.1 x hx, ?_⟩
  intro q hd
  rcases dec q hd with k | k
  · exact ⟨fun _ => k w h, fun _ => k x hx⟩
  · exact ⟨fun hq => (k x hx hq).elim, fun hq => (k w h hq).elim⟩

theorem cell_decides (p : Claim W) (w : W) (hd : d q) :
    Decides (Cell p d w) q := by
  by_cases hq : q w
  · exact .inl (fun _ h => (h.2 q hd).mpr hq)
  · exact .inr (fun _ h v => hq ((h.2 q hd).mp v))

/-- The largest admissible information state is decisive for the
    existence of any admissible state that licenses this answer. -/
theorem hearing (a d : Menu W) (p : Claim W) (w : W) :
    Heard a d p w ↔ p w ∧ Answer a p (Cell p d w) := by
  constructor
  · rintro ⟨e, h, say, dec⟩
    refine ⟨say.1 w h, fun _ v => v.1, ?_⟩
    intro q available k
    exact say.2 q available (fun x hx => k x (subset_cell h say dec x hx))
  · rintro ⟨h, say⟩
    exact ⟨Cell p d w, ⟨h, fun _ _ => Iff.rfl⟩, say, fun _ hd => cell_decides _ _ hd⟩

/-- All surviving utterance worlds exclude r exactly if at each r-world
    compatible with p some strict alternative covers that entire cell.
    The alternative may vary by cell. -/
theorem exclusion (a d : Menu W) (p r : Claim W) :
    Entails (Heard a d p) (deny r) ↔
      ∀ w, p w → r w → ∃ q, a q ∧ stronger q p ∧ Entails (Cell p d w) q := by
  constructor
  · intro h w hp hr
    apply Classical.byContradiction
    intro none
    apply h w _ hr
    apply (hearing a d p w).mpr
    refine ⟨hp, fun _ v => v.1, ?_⟩
    intro q live k sub
    exact Classical.byContradiction (fun bad => none ⟨q, live, ⟨sub,bad⟩, k⟩)
  · intro covers w heard hr
    obtain ⟨hp, say⟩ := (hearing a d p w).mp heard
    obtain ⟨q, live, s, k⟩ := covers w hp hr
    exact primary say live s k

def emptyMenu : Menu W := fun _ => False
def only (q : Claim W) : Menu W := fun r => r = q

theorem no_competence (a : Menu W) (p : Claim W) (w : W) :
    Heard a emptyMenu p w ↔ p w := by
  constructor
  · rintro ⟨_, h, say, _⟩
    exact say.1 w h
  · intro h
    exact ⟨p, h, ⟨fun _ hp => hp, fun _ _ k _ => k⟩, fun _ hd => hd.elim⟩

theorem opt_out (d : Menu W) (p : Claim W) (w : W) :
    Heard emptyMenu d p w ↔ p w := by
  rw [hearing]
  exact ⟨And.left, fun h => ⟨h, fun _ v => v.1, fun _ live => live.elim⟩⟩

theorem scalar (s : stronger q p) (w : W) :
    Heard (only q) (only q) p w ↔ p w ∧ ¬ q w := by
  constructor
  · rintro ⟨_, h, say, dec⟩
    exact ⟨say.1 w h, no_truth_without_accuracy say rfl s (dec q rfl) h⟩
  · rintro ⟨hp,hn⟩
    apply (hearing ..).mpr
    refine ⟨hp, fun _ h => h.1, ?_⟩
    rintro r (hr : r = q) k _
    subst r
    exact (hn (k w ⟨hp, fun _ _ => Iff.rfl⟩)).elim

/-- A truthful strengthening of a completed report changes its content.
    No proper strengthening is itself needed when all is already asserted. -/
theorem completed (s : stronger q p) (w : W) :
    Heard (only q) (only q) (fun x => p x ∧ q x) w ↔ q w := by
  constructor
  · rintro ⟨_, h, say, _⟩
    exact (say.1 w h).2
  · intro h
    apply (hearing ..).mpr
    refine ⟨⟨s.1 w h, h⟩, fun _ v => v.1, ?_⟩
    rintro r (hr : r = q) _ _ x hx
    exact hr.symm ▸ hx.2

/-! Two submitted reports. Each bit says that one was read. -/
namespace Reports
abbrev World := Bool × Bool
def someRead : Claim World := fun x => x.1 = true ∨ x.2 = true
def allRead : Claim World := fun x => x.1 = true ∧ x.2 = true
def part : Claim World := fun x => someRead x ∧ ¬ allRead x

theorem scale : stronger allRead someRead :=
  ⟨fun _ h => .inl h.1, fun h => Bool.noConfusion (h (true,false) (.inl rfl)).2⟩

theorem ordinary :
    Heard (only allRead) (only allRead) someRead (true,false) ∧
    ¬ Heard (only allRead) (only allRead) someRead (true,true) :=
  ⟨(scalar scale _).mpr ⟨.inl rfl, fun h => Bool.noConfusion h.2⟩,
    fun h => ((scalar scale _).mp h).2 ⟨rfl,rfl⟩⟩

theorem cancellation :
    Heard (only allRead) emptyMenu someRead (true,true) ∧
    Heard emptyMenu (only allRead) someRead (true,true) ∧
    Heard (only allRead) (only allRead) (fun x => someRead x ∧ allRead x) (true,true) ∧
    ¬ ∃ x, part x ∧ allRead x :=
  ⟨(no_competence ..).mpr (.inl rfl), (opt_out ..).mpr (.inl rfl),
    (completed scale _).mpr ⟨rfl,rfl⟩, fun ⟨_,h,k⟩ => h.2 k⟩

/-- Explicit suspension: some were read, and for all I know, all.
    The information state itself remains compatible with either outcome. -/
theorem suspension :
    ∃ e, Answer (only allRead) someRead e ∧
      e (true,false) ∧ e (true,true) ∧ ¬ Decides e allRead := by
  refine ⟨someRead, ⟨fun _ h => h, fun _ _ k _ => k⟩,
    .inl rfl, .inl rfl, ?_⟩
  rintro (yes | no)
  · exact Bool.noConfusion (yes (true,false) (.inl rfl)).2
  · exact no (true,true) (.inl rfl) ⟨rfl, rfl⟩

theorem mistaken :
    ∃ e, Answer (only allRead) someRead e ∧ Decides e allRead ∧
      K e (deny allRead) ∧ ¬e (true,true) ∧ e (true,false) ∧ allRead (true,true) := by
  obtain ⟨e,h,say,dec⟩ := ordinary.1
  have k := (strengthening say rfl scale).mpr (dec _ rfl)
  exact ⟨e,say,dec _ rfl,k,fun he => k _ he ⟨rfl,rfl⟩,h,rfl,rfl⟩

def both : Menu World := fun r => r = allRead ∨ r = part

theorem symmetry :
    Heard both emptyMenu someRead (true,true) ∧
    ∀ x, ¬ Heard both (only allRead) someRead x := by
  refine ⟨(no_competence ..).mpr (.inl rfl), ?_⟩
  rintro _ ⟨_,_,say,dec⟩
  have s : stronger part someRead :=
    ⟨fun _ h => h.1, fun h => (h (true,true) (.inl rfl)).2 ⟨rfl,rfl⟩⟩
  have k := (strengthening say (.inl rfl) scale).mpr (dec _ rfl)
  apply competing say (.inr rfl) s _ k
  intro x hp
  by_cases h : allRead x
  · exact .inl h
  · exact .inr ⟨hp,h⟩
end Reports
end Reconstruction

end Philosophy.Arguments.Implicature
end
