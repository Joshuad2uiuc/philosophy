module

public import Philosophy.Arguments.Covenants.Reconstruction

/-!
# Hobbes — Covenants and the sword

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Covenants

/-!
## Alternative premises

Does an uncertain deterrent give the same security when the promisor learns before replying
whether it will apply?
-/

namespace Alternatives
open Reconstruction Reconstruction.First Reconstruction.Second
def visible (t f e : Nat) (on : Bool) : Motive := ⟨t,if on then f else 0,e⟩
def pooled (t f e yes no : Nat) (_ : Unit) : Motive :=
  ⟨(yes+no)*t,yes*f,(yes+no)*e⟩

theorem aggregate_score (t f e yes no : Nat) (r : Second) :
    replyScore (pooled t f e yes no ()) r =
      yes * replyScore (visible t f e true) r + no * replyScore (visible t f e false) r := by
  cases r <;> simp [pooled, visible, replyScore, Nat.add_mul, Nat.mul_add, Nat.add_assoc]

theorem informed (t f e : Nat) :
    Assured grain either (visible t f e) ↔ t < e := by
  rw [assurance_iff]
  constructor
  · intro h
    simpa [visible] using h false trivial
  intro h s _
  cases s <;> simp [visible] <;> omega

theorem uncertain (t f e yes no : Nat) :
    Assured grain (fun _ => True) (pooled t f e yes no) ↔
      (yes+no)*t < yes*f + (yes+no)*e := by
  rw [assurance_iff]
  exact ⟨fun h => h () trivial, fun h _ _ => h⟩

theorem prior_security (t f e yes no : Nat) (live : 0 < yes+no)
    (safe : Assured grain either (visible t f e)) :
    Assured grain (fun _ => True) (pooled t f e yes no) := by
  rw [uncertain]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ((informed t f e).mp safe) live)
    (Nat.le_add_left _ _)

theorem timing :
    Assured grain (fun _ => True) (pooled 4 8 0 3 1) ∧
    ¬ Assured grain either (visible 4 8 0) ∧
    Rational (visible 4 8 0 false) breakWord ∧ Rational (visible 4 8 0 true) honor ∧
    weighted grain 3 1 withhold < weighted grain 3 1 deliver :=
  ⟨(uncertain ..).mpr (by decide), fun h => Nat.not_lt_zero 4 ((informed ..).mp h),
   (breach_iff _).mpr (by decide), (honor_iff _).mpr (by decide), by decide⟩

theorem tie :
    Rational (pooled 4 8 0 1 1 ()) honor ∧ Rational (pooled 4 8 0 1 1 ()) breakWord ∧
    ¬ Assured grain (fun _ => True) (pooled 4 8 0 1 1) :=
  ⟨(honor_iff _).mpr (by decide), (breach_iff _).mpr (by decide),
    fun h => Nat.lt_irrefl 8 ((uncertain ..).mp h)⟩
end Alternatives

/-!
## Boundary case

Does anticipated exclusion after breach suffice to make performance prudent?
-/

namespace Boundary
open Reconstruction First Second

inductive Evidence where | hidden | privateNotice | flagrant
inductive Reading where | advocacy | conduct
open Evidence Reading

def signal : Reading → Evidence → Bool
  | _, hidden => false
  | _, flagrant => true
  | advocacy, privateNotice => false
  | conduct, privateNotice => true

structure Case where
  view : Reading
  evidence : Evidence
  announced : Bool
  recover : Bool

/- Public advocacy can precede the present decision. A prior declaration
is taken back effectively by honoring only in the recovery branch. -/
def kept (s : Case) : Second → Bool
  | honor => !s.announced || s.recover
  | breakWord => !s.announced && !signal s.view s.evidence

def atRisk (s : Case) : Bool := kept s honor && !kept s breakWord

def motive (gain fine value : Nat) (s : Case) : Motive :=
  ⟨gain,fine,if atRisk s then value else 0⟩

def score (gain fine value : Nat) (s : Case) (r : Second) :=
  (if kept s r then value else 0) + match r with
  | honor => fine
  | breakWord => gain

theorem nested (s : Case) : kept s breakWord = true → kept s honor = true := by
  simp [kept]
  grind

theorem difference (g f v : Nat) (s : Case) (r : Second) :
    score g f v s r = replyScore (motive g f v s) r +
      (if kept s breakWord then v else 0) := by
  have h := nested s
  cases r <;> simp only [score,replyScore,motive,atRisk] <;> grind

theorem best (g f v : Nat) (s : Case) (r : Second) :
    Rational (motive g f v s) r ↔ ∀ t, score g f v s t ≤ score g f v s r := by
  simp only [difference,Nat.add_le_add_iff_right,Rational]

theorem strict (g f v : Nat) (s : Case) (cost : f ≤ g) (valuable : g < f+v) :
    ¬ Rational (motive g f v s) breakWord ↔
      kept s honor = true ∧ kept s breakWord = false := by
  rw [breach_iff]
  simp only [motive,atRisk]
  grind

def fresh (r : Reading) (e : Evidence) : Case := ⟨r,e,false,false⟩
def declared (repair : Bool) : Case := ⟨conduct,privateNotice,true,repair⟩

theorem quiet :
    Rational (motive 4 0 8 (fresh advocacy privateNotice)) breakWord ∧
    ¬ Rational (motive 4 0 8 (fresh conduct privateNotice)) breakWord ∧
    (∀ r, Rational (motive 4 0 8 (fresh r hidden)) breakWord) ∧
    (∀ r, ¬ Rational (motive 4 0 8 (fresh r flagrant)) breakWord) := by
  simp only [breach_iff]
  exact ⟨by decide,by decide,fun r => by cases r <;> decide,
    fun r => by cases r <;> decide⟩

theorem sunk :
    (∀ r, score 4 0 8 (declared false) r <
      score 4 0 8 (fresh conduct privateNotice) honor) ∧
    kept (declared false) breakWord = false ∧
    Rational (motive 4 0 8 (declared false)) breakWord ∧
    ¬ Rational (motive 4 0 8 (declared false)) honor ∧
    ¬ Rational (motive 4 0 8 (declared true)) breakWord := by
  simp only [breach_iff,honor_iff]
  exact ⟨fun r => by cases r <;> decide,rfl,by decide,by decide,by decide⟩

def secure (live : Case → Prop) (r : Second) :=
  ∀ s, live s → kept s r = true

def uncertain (r : Reading) (s : Case) :=
  s = fresh r hidden ∨ s = fresh r privateNotice

theorem prospect (r : Reading) :
    secure (uncertain r) honor ∧
    (secure (uncertain r) breakWord ↔ r = advocacy) ∧
    ¬ Assured grain (uncertain r) (motive 4 0 8) := by
  refine ⟨?_,?_,?_⟩
  · rintro s (rfl|rfl) <;> rfl
  · constructor
    · intro h
      have n := h (fresh r privateNotice) (Or.inr rfl)
      cases r
      · rfl
      · cases n
    · rintro rfl s (rfl|rfl) <;> rfl
  · intro h
    have claim := (assurance_iff ..).mp h _ (Or.inl rfl)
    exact Nat.not_le_of_lt claim ((breach_iff _).mp (quiet.2.2.1 r))

theorem upstream (d : Stake) (live : Case → Prop) (g f v : Nat)
    (cost : f ≤ g) (valuable : g < f+v) :
    (∀ s, live s → ∀ a r, Sequential d (motive g f v s) a r →
      a = deliver ∧ r = honor) ↔
    ∀ s, live s → kept s honor = true ∧ kept s breakWord = false := by
  rw [← assurance_in_play,assurance_iff]
  have key (s : Case) := strict g f v s cost valuable
  simp only [breach_iff,Nat.not_le] at key
  exact ⟨fun h s a => (key s).mp (h s a),fun h s a => (key s).mpr (h s a)⟩

theorem tie (d : Stake) (s : Case) (g f v : Nat)
    (eq : (motive g f v s).penalty + (motive g f v s).exclusion = g) :
    Rational (motive g f v s) honor ∧ Rational (motive g f v s) breakWord ∧
    Sequential d (motive g f v s) deliver honor ∧
    Sequential d (motive g f v s) withhold breakWord ∧
    ¬ Assured d (· = s) (motive g f v) := by
  obtain ⟨h,b⟩ := (indifference d (motive g f v s)).mpr eq
  exact ⟨h.1,b.1,h,b,fun claim =>
    Nat.not_le_of_lt ((assurance_iff ..).mp claim s rfl) ((breach_iff _).mp b.1)⟩

theorem boundary :
    let s := fresh conduct privateNotice
    Rational (motive 4 0 4 s) honor ∧
    ¬ Assured grain (· = s) (motive 4 0 4) ∧
    Assured grain (· = s) (motive 4 0 5) := by
  let s := fresh conduct privateNotice
  obtain ⟨h,_,_,_,no⟩ := tie grain s 4 0 4 rfl
  exact ⟨h,no,(assurance_iff ..).mpr (by rintro _ rfl; decide)⟩

end Boundary

/-!
## Related arguments

When would a warning prompt allies to exclude a covenant breaker, and would that make first
delivery secure?
-/

namespace Exchange
open Reconstruction First Second

-- Four equiprobable outcomes. An accusation occurs once after performance
-- and three times after breach. False means silence, true a warning.
structure Policy where
  quiet : Bool
  warned : Bool
  deriving DecidableEq

def admit : Policy := ⟨true,true⟩
def screen : Policy := ⟨true,false⟩
def refuse : Policy := ⟨false,false⟩

def best (safe danger : Nat) (yes : Bool) :=
  if yes then danger ≤ safe else safe ≤ danger

-- Equal benefit and loss per safe and risky partner, weighted by the
-- likelihood of each signal. Silence and warning are evaluated separately.
def rational (h b : Nat) (p : Policy) :=
  best (3*h) b p.quiet ∧ best h (3*b) p.warned

theorem conditions (h b : Nat) :
    (rational h b screen ↔ b ≤ 3*h ∧ h ≤ 3*b) ∧
    (rational h b admit ↔ 3*b ≤ h) ∧ (rational h b refuse ↔ 3*h ≤ b) := by
  simp [rational, best, screen, admit, refuse]
  omega

theorem unique (h b : Nat) :
    (∀ p, rational h b p → p = screen) ↔ b < 3*h ∧ h < 3*b := by
  constructor
  · intro one
    have top : ¬3*b ≤ h := fun e => (by decide : admit ≠ screen)
      (one _ ((conditions h b).2.1.mpr e))
    have low : ¬3*h ≤ b := fun e => (by decide : refuse ≠ screen)
      (one _ ((conditions h b).2.2.mpr e))
    omega
  rintro ⟨low,high⟩ ⟨q,w⟩ hp
  cases q <;> cases w <;> simp [rational, best,screen] at * <;> omega

theorem live_policy (h b : Nat) : ∃ p, rational h b p := by
  by_cases yes : 3*b ≤ h
  · exact ⟨admit,(conditions h b).2.1.mpr yes⟩
  by_cases no : 3*h ≤ b
  · exact ⟨refuse,(conditions h b).2.2.mpr no⟩
  exact ⟨screen,(conditions h b).1.mpr (by omega)⟩

def pay (p : Policy) (gain fine support : Nat) : Second → Nat
  | honor => 4*fine + (if p.quiet then 3*support else 0) + (if p.warned then support else 0)
  | breakWord => 4*gain + (if p.quiet then support else 0) + (if p.warned then 3*support else 0)

def terms (p : Policy) (g f v : Nat) : Motive :=
  ⟨4*g,4*f,if p = screen then 2*v else 0⟩

theorem bridge (p : Policy) (g f v h b : Nat) (live : 0 < h+b)
    (opt : rational h b p) (r : Second) :
    Rational (terms p g f v) r ↔ ∀ t, pay p g f v t ≤ pay p g f v r := by
  have opts (P : Second → Prop) : (∀ t, P t) ↔ P honor ∧ P breakWord :=
    ⟨fun k => ⟨k _,k _⟩, by rintro ⟨a,c⟩ t; cases t <;> assumption⟩
  rcases p with ⟨q,w⟩
  cases q <;> cases w <;> cases r <;>
    simp [rational,best,Rational,terms,replyScore,opts,screen,pay] at * <;> omega

def safe (h b g f v : Nat) := Assured grain (rational h b) (fun p => terms p g f v)

theorem cutoff (h b g f v : Nat) :
    safe h b g f v ↔ g < f ∨ (b < 3*h ∧ h < 3*b ∧ 4*g < 4*f + 2*v) := by
  unfold safe
  rw [assurance_iff]
  simp only [terms]
  constructor
  · intro all
    by_cases under : g < f
    · exact .inl under
    have only : ∀ p, rational h b p → p = screen := by
      intro p ok
      apply Classical.byContradiction; intro ne
      have := all p ok
      simp [ne] at this
      omega
    obtain ⟨u,v'⟩ := (unique h b).mp only
    have cert := all screen ((conditions h b).1.mpr (by omega))
    exact .inr ⟨u,v',by simpa using cert⟩
  rintro (winning|⟨lo,hi,margin⟩) p alt
  · omega
  rw [(unique h b).mpr ⟨lo,hi⟩ p alt]; simpa

theorem in_play (h b g f v : Nat) :
    (∀ p, rational h b p → ∀ a r, Sequential grain (terms p g f v) a r →
        a = deliver ∧ r = honor) ↔
    g < f ∨ (b < 3*h ∧ h < 3*b ∧ 4*g < 4*f + 2*v) :=
  (assurance_in_play grain _ _).symm.trans (cutoff h b g f v)

theorem controls :
    safe 2 1 3 0 8 ∧ ¬safe 3 1 3 0 8 ∧ ¬safe 1 4 3 0 8 ∧
    ¬safe 2 1 4 0 8 ∧ safe 3 1 4 5 0 ∧
    rational 3 1 screen ∧ rational 3 1 admit ∧
    Rational (terms screen 4 0 8) honor ∧ Rational (terms screen 4 0 8) breakWord := by
  simp [cutoff, (conditions _ _).1, (conditions _ _).2.1, honor_iff, breach_iff, terms]

-- The recommendation depends on future danger. The report concerns the past.
structure History where
  honorSafe : Nat
  honorUnsafe : Nat
  breachSafe : Nat
  breachUnsafe : Nat

def chooses (H : History) (p : Policy) :=
  best (3*H.honorSafe+H.breachSafe) (3*H.honorUnsafe+H.breachUnsafe) p.quiet ∧
  best (H.honorSafe+3*H.breachSafe) (H.honorUnsafe+3*H.breachUnsafe) p.warned

theorem prediction (h b : Nat) (p : Policy) :
    chooses ⟨h,0,0,b⟩ p ↔ rational h b p := by simp [chooses,rational]

theorem new_task :
    (∀ p, chooses ⟨6,0,0,3⟩ p ↔ p = screen) ∧
    (∀ p, chooses ⟨4,2,2,1⟩ p ↔ p = admit) ∧
    Rational (terms admit 3 0 8) breakWord ∧
    ¬Rational (terms screen 3 0 8) breakWord := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨q,w⟩; cases q <;> cases w <;> simp [chooses,best,screen]
  · rintro ⟨q,w⟩; cases q <;> cases w <;> simp [chooses,best,admit]
  · rw [breach_iff]; simp [terms, screen, admit]
  rw [breach_iff]; simp [terms]

-- The supplier sees a private indication of low temptation. The ally
-- observes only the report, with pooled counts n of low and m of high.
def pool (n m : Nat) (x y : Second) : History :=
  ⟨match x with | honor => n | breakWord => 0,
   match y with | honor => m | breakWord => 0,
   match x with | honor => 0 | breakWord => n,
   match y with | honor => 0 | breakWord => m⟩

def optimal (p : Policy) (g : Nat) (r : Second) :=
  pay p g 0 8 honor ≤ pay p g 0 8 r ∧ pay p g 0 8 breakWord ≤ pay p g 0 8 r

def joint (n m : Nat) (p : Policy) (x y : Second) :=
  chooses (pool n m x y) p ∧ optimal p 3 x ∧ optimal p 5 y

theorem separation (n m : Nat) (p : Policy) :
    joint n m p honor breakWord ↔ p = screen ∧ m ≤ 3*n ∧ n ≤ 3*m := by
  obtain ⟨q,w⟩ := p
  cases q <;> cases w <;>
    simp [joint,pool,prediction,rational,best,optimal,pay,screen]

theorem pooling (n m : Nat) :
    joint n m admit breakWord breakWord ↔ m ≤ n := by
  simp [joint,pool,chooses,best,optimal,pay,admit]
  omega

theorem two_forecasts :
    joint 2 1 screen honor breakWord ∧ joint 2 1 admit breakWord breakWord ∧
    Sequential grain (terms screen 3 0 8) deliver honor ∧
    Sequential grain (terms admit 3 0 8) withhold breakWord := by
  rw [separation,pooling]; simp [equilibrium_iff,terms,admit,screen]

theorem publicly_known (n : Nat) (pos : 0 < n) :
    (∀ p, chooses (pool n 0 honor breakWord) p ↔ p = admit) ∧ ¬safe n 0 3 0 8 := by
  constructor
  · rintro ⟨q,w⟩
    cases q <;> cases w <;> simp [pool,chooses,best,admit] <;> omega
  rw [cutoff]; omega

theorem all_live :
    safe 2 1 3 0 8 ∧ ¬Assured grain (fun _ : Bool => True)
      (fun high => terms screen (if high then 5 else 3) 0 8) := by
  refine ⟨controls.1,?_⟩
  rw [assurance_iff]
  intro all
  have := all true trivial
  simp [terms] at this

def contrary : Policy := ⟨false,true⟩

theorem reverse_warning :
    chooses (pool 1 1 breakWord breakWord) contrary ∧
    Rational (terms contrary 3 4 8) honor ∧
    pay contrary 3 4 8 honor < pay contrary 3 4 8 breakWord := by
  simp [chooses,pool,contrary,best,terms,screen,honor_iff,pay]

theorem restricted_bridge (p : Policy) (g : Nat) (pos : 0 < g) (r : Second) :
    Rational (terms p g 0 8) r ↔ optimal p g r := by
  rcases p with ⟨q,w⟩
  cases q <;> cases w <;> cases r <;>
    simp [terms,optimal,pay,honor_iff,breach_iff,screen] <;> omega

-- Remove false accusations. Three out of four breaches are still detected.
-- At a signal with zero mass both postures satisfy the inequalities.
def clean (h b : Nat) (p : Policy) :=
  best (4*h) b p.quiet ∧ best 0 (3*b) p.warned

def changed (p : Policy) : Motive :=
  ⟨12,0,if p = screen then 3*8 else 0⟩

def cleanPay (p : Policy) : Second → Nat
  | honor => if p.quiet then 4*8 else 0
  | breakWord => 12 + (if p.quiet then 8 else 0) + (if p.warned then 3*8 else 0)

theorem clean_bridge (p : Policy) (r : Second) :
    Rational (changed p) r ↔ ∀ t, cleanPay p t ≤ cleanPay p r := by
  have opts (P : Second → Prop) : (∀ t, P t) ↔ P honor ∧ P breakWord :=
    ⟨fun k => ⟨k _,k _⟩, by rintro ⟨a,c⟩ t; cases t <;> assumption⟩
  rcases p with ⟨q,w⟩
  cases q <;> cases w <;> cases r <;>
    simp [honor_iff,breach_iff,changed,screen,opts,cleanPay]

theorem unheard (n : Nat) (pos : 0 < n) :
    ¬rational n 0 screen ∧ clean n 0 screen ∧ clean n 0 admit ∧
    Sequential grain (changed screen) deliver honor ∧
    Sequential grain (changed admit) withhold breakWord ∧
    ¬Assured grain (clean n 0) changed := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [(conditions _ _).1]; omega
  · simp [clean,best,screen]
  · simp [clean,best,admit]
  · simp [equilibrium_iff,changed]
  · simp [equilibrium_iff,changed,admit,screen]
  rw [assurance_iff]
  intro all
  have := all admit (by simp [clean,best,admit])
  simp [changed,screen,admit] at this

theorem all_forecasts :
    ¬Assured grain (fun p => ∃ x y, joint 2 1 p x y) (fun p => terms p 3 0 8) := by
  rw [assurance_in_play]
  intro all
  have h := all admit ⟨_,_,two_forecasts.2.1⟩ _ _ two_forecasts.2.2.2
  cases h.1

end Exchange

end Philosophy.Arguments.Covenants
end
