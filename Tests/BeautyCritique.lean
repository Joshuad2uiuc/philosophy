module

import Philosophy.Critiques.Beauty

namespace Tests.BeautyCritique
open Philosophy.Epistemology.SleepingBeauty
open Philosophy.Critiques.Beauty Pust

-- Both original tables are live witnesses. Each permits a proxy despite
-- lacking a row at the earlier time for the later temporal object.
example : ∃ (w : Table) (answer : Odds), w.Protocol ∧
    w.awake.Has 1 3 ∧ answer.Has 1 2 ∧ ByProxy w 0 1 answer ∧
    ¬ ByRestriction w 0 (.nowMonday 1) answer := by
  obtain ⟨w,x,d,p,l,i,u,f,_⟩ := Elga.possible
  obtain ⟨third,_,_,absent⟩ := elga_identity (by decide : 0 < 1) p l i u f
  have proxy := (elga_proxy 0 (todayMonday 1) p l i f).mpr ⟨rfl,third⟩
  exact ⟨w,x,p,third,f,proxy,absent⟩

example : ∃ (w : Table) (answer : Odds), w.Protocol ∧
    w.awake.Has 1 2 ∧ answer.Has 2 3 ∧ ByProxy w 0 1 answer ∧
    ¬ ByRestriction w 0 (.nowMonday 1) answer := by
  obtain ⟨w,s,x,e,f,n,i,p,y,u,_⟩ := Lewis.possible
  obtain ⟨half,_,second,_,absent⟩ := lewis_identity (by decide : 0 < 1) f n i p y u
  have proxy := (lewis_proxy (after := x) 0 (todayMonday 1) f n i p y).2.mpr ⟨rfl,second⟩
  exact ⟨w,x,p,half,second,proxy,absent⟩

-- After a full day, neither of the two initial dates would still be Monday.
-- Keep the original number to isolate the loss of agreement on dates.
example {w : Table} {answer : Odds} (u : w.Update answer) :
    Substitute w 0 (todayMonday 1) answer ∧
    ¬ Substitute w 0 (fun _ => False) answer := by
  refine ⟨(substitute_iff _ _).mpr ⟨rfl,u⟩,fun bad => ?_⟩
  have date := (substitute_iff _ _).mp bad |>.1
  exact (congrFun date .monday).mp trivial

-- Equal tails weights do actual work. Agreement on the question and an
-- updated half can coexist with a waking value different from one third.
example : ∃ (w : Table) (answer : Odds), w.Protocol ∧ ¬ w.Symmetry ∧
    ByProxy w 0 1 answer ∧ answer.Has 1 2 ∧ ¬ w.awake.Has 1 3 := by
  obtain ⟨w,x,p,u,h,s,a⟩ := Elga.without_symmetry
  exact ⟨w,x,p,s,(proxy_iff _ _).mpr u,h,a⟩

-- Both priors allow the very same later answer on an arbitrary scale.
example : ∃ a b : Table, a.awake.Has 1 3 ∧ b.awake.Has 1 2 ∧
    ByProxy a 0 1 ⟨7,7⟩ ∧ ¬ ByProxy b 0 1 ⟨7,7⟩ := by
  have f : (Odds.mk 7 7).Has 1 2 := ⟨by decide,by decide,rfl⟩
  obtain ⟨a,b,_,_,_,_,_,_,⟨_,pa,t⟩,_,pb,h,_⟩ := elga_fair 0 1 f
  exact ⟨a,b,t,h,pa,pb⟩

-- Change the proposed answer and leave Lewis's prior untouched.
example : ∃ (w : Table) (x : Odds), w.awake.Has 1 2 ∧ w.onMonday.Has 2 3 ∧
    ¬ ByProxy w 0 1 ⟨3,3⟩ ∧ x.Has 2 3 ∧ ByProxy w 0 1 x := by
  obtain ⟨w,s,_,e,f,n,i,p,y,_⟩ := Lewis.possible
  have three : (Odds.mk 3 3).Has 1 2 := ⟨by decide,by decide,rfl⟩
  obtain ⟨h,c,_,no,x,hx,_,yes⟩ := lewis_fair 0 1 f n i p y three
  exact ⟨w,x,h,c,no,hx,yes⟩

-- A change to the experimental schedule can remove the conflict.
example : ∃ (w : Table) (x : Odds), 0 < w.ht ∧ w.awake.Has 1 2 ∧
    x.Has 1 2 ∧ ByProxy w 0 1 x := by
  obtain ⟨w,x,_,ht,_,h,f,u⟩ := heads_on_tuesday
  exact ⟨w,x,ht,h,f,(proxy_iff _ _).mpr u⟩

end Tests.BeautyCritique
