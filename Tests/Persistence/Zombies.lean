module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Zombies (040)

Compare two minimal role duplicates at a fixed location with one fixed secondary phenomenal
question. Test bits record differences between fillers under two prespecified physical predicates.
This pair cannot establish global constitution.

 5  f  the raw fillers are identical
 8  i  extra diagnostic was chosen before observing experience
16  q  phenomenal verdicts agree
19  t  an extra diagnostic distinguishes
23  x  first physical predicate distinguishes
24  y  second physical predicate distinguishes
25  z  the pair includes the actual world
-/

namespace Tests.Persistence.Zombies

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 29 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16))]
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16))]
      (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25)]
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25)]
      (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 5))]
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_6 :
    valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 5))]
      (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 16)) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))

theorem stage_7 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 5))]
      (conj (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 16)) (imp (atom 16) (conj
      (imp (atom 23) bot) (imp (atom 24) bot)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5))]
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5))]
      (conj (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 16)) (imp (atom 16) (conj
      (imp (atom 23) bot) (imp (atom 24) bot)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5))]
      (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 16)) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))

theorem stage_11 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5))]
      (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (conj (atom 8) (atom 19))
      bot))) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (conj (atom 8) (atom 19))
      bot))) (atom 16)) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_14 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (conj (atom 8) (atom 19))
      bot))) (atom 16)) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_16 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (conj (atom 25) (atom 5)) (atom 16)),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (conj (atom 25) (atom 5)) (atom 16)),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (conj (atom 8) (atom 19))
      bot))) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (conj (atom 25) (atom 5)) (atom 16)),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      (imp (conj (atom 25) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (conj (atom 8)
      (atom 19)) bot)))) (atom 16)) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.head
    _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_19 :
    ¬valid
      []
      (imp (imp (atom 23) bot) (atom 16)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (conj (conj (conj (conj (imp (atom 5) bot) (imp (atom 16) bot)) (imp (atom 23) bot)) (imp (atom
         24) bot)) (atom 25))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_21 :
    valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (conj (conj (atom 5) (atom 25)) (imp (atom 16) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))))))

theorem stage_22 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (imp (atom 23) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (imp (atom 24) bot)) (atom 5))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (atom 25),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (atom 5) (atom 16)),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 5) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot)))),
       (imp (conj (atom 25) (atom 5)) (atom 16)),
       (imp (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (imp (atom 19) bot))) (atom 5)),
       (atom 8)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 0 -/
-- The menu search supplied no additional Lean certificates for this topic.

end Tests.Persistence.Zombies
