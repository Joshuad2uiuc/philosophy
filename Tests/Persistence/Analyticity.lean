module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Analyticity (078)

Fix the old married person and bachelor and all old extensions. Vary only a third person.
Agreement here is pointwise in this enlarged population, with no test of arbitrary modal contexts.

 0  a  new person is an adult
 1  b  new person is a bachelor
12  m  new person is a man
17  r  registry lists this person as eligible
21  v  new person has taken an excluding vow
22  w  new person is married
-/

namespace Tests.Persistence.Analyticity

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 26 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0)]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0),
       (imp (atom 1) (imp (atom 21) bot))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_7 :
    valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot))) (imp
      (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot)) (atom 1))) :=
  (.both (.intro_imp (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))) (.intro_imp (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))

theorem stage_8 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot))) (imp
      (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot)) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (imp (atom 1) (conj (imp (atom 21) bot) (atom 0))),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (imp (atom 1) (conj (imp (atom 21) bot) (atom 0))),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot))) (imp
      (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot)) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (imp (atom 1) (conj (imp (atom 21) bot) (atom 0))),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot))
      (atom 0))) (imp (conj (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot)) (atom
      0)) (atom 1))) :=
  (.both (.intro_imp (.both (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _)
    (.use (.tail _ (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))))))))))

theorem stage_13 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (imp (atom 1) (conj (imp (atom 21) bot) (atom 0))),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (imp (atom 1) (conj (imp (atom 21) bot) (atom 0))),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      (conj (imp (atom 1) (conj (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot))
      (atom 0))) (imp (conj (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 21) bot)) (atom
      0)) (atom 1))) :=
  (.both (.intro_imp (.both (.both (.both (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.head _)) (.use (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.unpack (.head _) (.use (.tail _ (.head _))))))) (.intro_imp (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))))))))))

theorem stage_15 :
    ¬valid
      []
      (conj (imp (atom 1) (conj (atom 12) (imp (atom 22) bot))) (imp (conj (atom 12) (imp (atom
      22) bot)) (atom 1))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (conj (atom 12) (imp (atom 22) bot)) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 1) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))

theorem stage_18 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0),
       (imp (atom 1) (imp (atom 21) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (atom 0),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (imp (atom 1) (imp (atom 21) bot)),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (conj (atom 12) (imp (atom 22) bot)),
       (imp (atom 1) (conj (imp (atom 21) bot) (atom 0))),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 1) (imp (atom 22) bot)),
       (imp (atom 1) (atom 12)),
       (imp (atom 1) (conj (imp (atom 21) bot) (atom 0))),
       (imp (conj (conj (atom 12) (imp (atom 22) bot)) (atom 0)) (atom 17)),
       (imp (conj (atom 17) (imp (atom 21) bot)) (atom 1))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 0 -/
-- The menu search supplied no additional Lean certificates for this topic.

end Tests.Persistence.Analyticity
