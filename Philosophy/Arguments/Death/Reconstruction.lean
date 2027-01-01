module

public import Std

/-!
# Epicurus — Why death is nothing to us

Can dying earlier make a person worse off if there is no time when that person feels worse?
-/

@[expose] public section
namespace Philosophy.Arguments.Death

namespace Reconstruction

/-- A life is a nonempty finite sequence of periods with experiential
scores. There is no score at a date after the last period. -/
structure Life where
  first : Int
  rest : List Int

def scores (l : Life) := l.first :: l.rest
def experience (l : Life) (t : Nat) : Option Int := (scores l)[t]?
def extend (l : Life) (tail : List Int) : Life := ⟨l.first,l.rest ++ tail⟩
def brief (x : Int) : Life := ⟨x,[]⟩

abbrev Condition := Nat → Prop
abbrev Link := Nat → Nat → Prop
abbrev Policy := Life → Condition → Prop

def dead (l : Life) : Condition := fun t => (scores l).length ≤ t
def Alive (l : Life) (t : Nat) := ∃ value, experience l t = some value

theorem present_iff (l : Life) (t : Nat) : Alive l t ↔ t < (scores l).length := by
  constructor
  · rintro ⟨x,hx⟩
    exact (List.getElem?_eq_some_iff.mp hx).choose
  · exact fun h => ⟨_,List.getElem?_eq_getElem h⟩

theorem absence (l : Life) (t : Nat) (d : dead l t) : experience l t = none :=
  List.getElem?_eq_none d

/-- A condition counts for this subject only if it has some lived
manifestation linked to a date of its occurrence. -/
def Experiential (r : Link) (matters : Policy) :=
  ∀ l e, matters l e → ∃ t u, e t ∧ r t u ∧ Alive l u

def Forward (r : Link) := ∀ t u, r t u → t ≤ u

theorem epicurus (r : Link) (matters : Policy) (sensory : Experiential r matters)
    (direction : Forward r) (l : Life) : ¬ matters l (dead l) := by
  intro h
  obtain ⟨t,u,ht,link,x,hx⟩ := sensory l (dead l) h
  have du : dead l u := Nat.le_trans ht (direction t u link)
  rw [absence l u du] at hx
  contradiction

/-- An example of a policy with a genuinely adverse witness. -/
def Pain (r : Link) : Policy := fun l e =>
  ∃ t u, e t ∧ r t u ∧ ∃ score, experience l u = some score ∧ score < 0

theorem pain_sensory (r : Link) : Experiential r (Pain r) := by
  rintro l e ⟨t,u,ht,hu,x,hx,_⟩
  exact ⟨t,u,ht,hu,x,hx⟩

/-- Quantifying over all lengths makes the direction of the link exact.
If a backward link is admitted, take a life ending just after its target. -/
theorem timing (r : Link) :
    (∀ p, Experiential r p → ∀ l, ¬ p l (dead l)) ↔ Forward r := by
  constructor
  · intro safe t u link
    by_cases order : t ≤ u
    · exact order
    · let l : Life := ⟨-1,List.replicate u (-1)⟩
      have shape : scores l = List.replicate (u+1) (-1) := by
        rw [List.replicate_succ]
        rfl
      apply False.elim (safe (Pain r) (pain_sensory r) l ?_)
      refine ⟨t,u,?_,link,-1,?_,by decide⟩
      · unfold dead
        rw [shape,List.length_replicate]
        omega
      · unfold experience
        rw [shape,List.getElem?_replicate]
        exact ite_eq_left (Nat.lt_succ_self u)
  · exact fun f p licensed l => epicurus r p licensed f l

theorem anticipation :
    let l := brief (-1)
    Pain Eq l (fun t => t = 0) ∧ ¬ Pain Eq l (dead l) ∧
    Pain (fun t u => u < t) l (dead l) := by
  exact ⟨⟨0,0,rfl,rfl,-1,rfl,by decide⟩,
    epicurus Eq _ (pain_sensory Eq) (fun _ _ h => Nat.le_of_eq h) _,
    ⟨1,0,Nat.le_refl _,by decide,-1,rfl,by decide⟩⟩

/-- Comparative harm evaluates a whole life against a specified alternative
for the same subject. A local comparison requires two actual scores. -/
abbrev Ranking := Life → Int
def Loss (v : Ranking) (l alternative : Life) := v l < v alternative
def WorseAt (l alternative : Life) (t : Nat) :=
  ∃ x y, experience l t = some x ∧ experience alternative t = some y ∧ x < y

theorem shared (l : Life) (tail : List Int) (t : Nat) (alive : Alive l t) :
    experience (extend l tail) t = experience l t := by
  change (scores l ++ tail)[t]? = (scores l)[t]?
  exact List.getElem?_append_left ((present_iff l t).mp alive)

theorem no_date (l : Life) (tail : List Int) (t : Nat) :
    ¬ WorseAt l (extend l tail) t ∧ ¬ WorseAt (extend l tail) l t := by
  constructor
  · rintro ⟨x,y,hx,hy,lt⟩
    rw [shared l tail t ⟨x,hx⟩,hx] at hy
    exact (Int.ne_of_lt lt) (Option.some.inj hy)
  · rintro ⟨x,y,hx,hy,lt⟩
    rw [shared l tail t ⟨y,hy⟩,hy] at hx
    exact (Int.ne_of_lt lt) (Option.some.inj hx).symm

/-- Strong reading of the timing challenge for every pair of possible
lives. This is an additional demand on a comparative theory. -/
def Local (v : Ranking) := ∀ l k, Loss v l k → ∃ t, WorseAt l k t

theorem neutral (v : Ranking) (locality : Local v) (l : Life) (tail : List Int) :
    v (extend l tail) = v l := by
  have nonloss : ¬ v l < v (extend l tail) := by
    intro h
    obtain ⟨t,d⟩ := locality _ _ h
    exact (no_date _ _ _).1 d
  have nongain : ¬ v (extend l tail) < v l := by
    intro h
    obtain ⟨t,d⟩ := locality _ _ h
    exact (no_date _ _ _).2 d
  omega

theorem first_score (v : Ranking) (locality : Local v) (l : Life) :
    v l = v (brief l.first) := by
  have extend_first : extend (brief l.first) l.rest = l := by cases l; rfl
  exact extend_first ▸ neutral v locality (brief l.first) l.rest

theorem first_only (v : Ranking) :
    Local v ↔ ∃ f : Int → Int, (∀ x y, x ≤ y → f x ≤ f y) ∧
      ∀ l, v l = f l.first := by
  constructor
  · intro loc
    refine ⟨fun x => v (brief x), ?_, first_score v loc⟩
    intro x y le
    change v (brief x) ≤ v (brief y)
    by_cases e : v (brief x) ≤ v (brief y)
    · exact e
    · have bad : v (brief y) < v (brief x) := by omega
      obtain ⟨t,a,b,ha,hb,lt⟩ := loc _ _ bad
      cases t with
      | zero =>
        have ya : y = a := Option.some.inj ha
        have xb : x = b := Option.some.inj hb
        omega
      | succ i => simp [experience,scores,brief] at ha
  · rintro ⟨f,mono,rep⟩ l k lower
    unfold Loss at lower
    rw [rep l,rep k] at lower
    refine ⟨0,l.first,k.first,rfl,rfl,?_⟩
    by_cases lt : l.first < k.first
    · exact lt
    · have rev := mono k.first l.first (by omega)
      omega

/-- Restricting the challenge to the one direction 'premature death
harms' yields a weaker exact condition. -/
def LocalShortening (v : Ranking) :=
  ∀ l tail, Loss v l (extend l tail) → ∃ t, WorseAt l (extend l tail) t

theorem shortening_iff (v : Ranking) : LocalShortening v ↔
    ∀ l tail, v (extend l tail) ≤ v l := by
  constructor
  · intro loc l tail
    have nonloss : ¬ v l < v (extend l tail) := by
      intro h
      obtain ⟨t,d⟩ := loc l tail h
      exact (no_date l tail t).1 d
    omega
  · intro anti l tail h
    exact False.elim ((Int.not_lt.mpr (anti l tail)) h)

/-- A ranking that charges one unit for each additional period satisfies
the one-sided requirement while still depending on duration. -/
def durationCost (l : Life) : Int := - Int.ofNat (scores l).length

theorem strict_difference : LocalShortening durationCost ∧ ¬ Local durationCost ∧
    Local (fun l => l.first) := by
  refine ⟨(shortening_iff _).mpr ?_, ?_, (first_only _).mpr ⟨id,fun _ _ h => h,fun _ => rfl⟩⟩
  · intro l tail
    simp [durationCost,scores,extend]
    omega
  · intro h
    have bad := neutral durationCost h (brief 1) [2]
    exact (by decide : durationCost (extend (brief 1) [2]) ≠ durationCost (brief 1)) bad

def total (l : Life) := (scores l).sum

theorem loss_iff (l : Life) (tail : List Int) :
    Loss total l (extend l tail) ↔ 0 < tail.sum := by
  change (scores l).sum < (scores l ++ tail).sum ↔ _
  rw [List.sum_append]
  omega

/-- Both temporal premises hold for the same person whose life is
shorter than a better alternative. -/
theorem deprivation (l : Life) (tail : List Int) (positive : 0 < tail.sum) :
    (∀ r p, Experiential r p → Forward r → ¬ p l (dead l)) ∧
    Loss total l (extend l tail) ∧ (∀ t, ¬ WorseAt l (extend l tail) t) :=
  ⟨fun r p h k => epicurus r p h k l, (loss_iff l tail).mpr positive,
    fun t => (no_date _ _ t).1⟩

theorem continuation_matters :
    let l : Life := ⟨2,[1]⟩
    Loss total l (extend l [3]) ∧ total l = total (extend l [2,-2]) ∧
    Loss total (extend l [-3]) l ∧ ¬ LocalShortening total := by
  refine ⟨(loss_iff _ _).mpr (by decide),rfl,?_,?_⟩
  · unfold Loss total
    decide
  · intro loc
    have bad := (shortening_iff total).mp loc (brief 1) [3]
    exact (Int.not_lt.mpr bad) ((loss_iff _ _).mpr (by decide))

end Reconstruction

end Philosophy.Arguments.Death
end
