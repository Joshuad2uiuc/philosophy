module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Indiscernibles (048)

Compare neighboring or opposite square positions, plus a coincident control. The edge predicate is
always available. The recorded binary test is the union of distance tests actually consulted.
Symmetry of primitive descriptions is supplied separately.

 3  d  centers separated
 4  e  one edge length apart
10  k  exact diagonal predicate available
15  p  positive distance predicate available
17  r  the binary test relates the pair
18  s  the test admits a self-pair
20  u  unary descriptions agree
21  v  a symmetry preserves all primitives and carries the first position to the second
-/

namespace Tests.Persistence.Indiscernibles

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 60 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (atom 4)) (imp (atom 4) (atom 17))),
       (conj (imp (atom 10) bot) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (atom 4)) (imp (atom 4) (atom 17))),
       (conj (imp (atom 10) bot) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (atom 4)) (imp (atom 4) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_4 :
    valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (atom 10)))) (imp (disj (atom 4) (conj (atom 3)
         (atom 10))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem stage_5 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (atom 10)))) (imp (disj (atom 4) (conj (atom 3)
         (atom 10))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (conj (conj (atom 17) (imp (atom 18) bot)) (imp (atom 20) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (atom 10)))) (imp (disj (atom 4) (conj (atom 3)
         (atom 10))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_7 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (atom 10)))) (imp (disj (atom 4) (conj (atom 3)
         (atom 10))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (conj (conj (atom 17) (imp (atom 18) bot)) (imp (atom 20) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_8 :
    valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))))) (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (conj (conj (atom 17) (imp (atom 18) bot)) (imp (atom 20) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7] rfl

theorem stage_10 :
    valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (conj (conj (atom 17) (imp (atom 18) bot)) (atom 20)) :=
  (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.use (.head _)))))))))) (.use (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.use (.head _))))

theorem stage_11 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 7, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (conj (conj (atom 17) (imp (atom 18) bot)) (atom 20)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 7, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20))]
      (conj (conj (atom 17) (imp (atom 18) bot)) (atom 20)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_16 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      (conj (conj (atom 17) (imp (atom 18) bot)) (atom 20)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_18 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      (conj (conj (atom 17) (imp (atom 18) bot)) (atom 20)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      (conj (imp (atom 21) (atom 20)) (conj (imp (atom 3) (conj (atom 17) (imp (atom 18) bot)))
      (imp (conj (atom 17) (imp (atom 18) bot)) (atom 3)))) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.both (.intro_imp (.both (.unpack (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.use (.head _))))))))))

theorem stage_20 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      (conj (imp (atom 21) (atom 20)) (conj (imp (atom 3) (conj (atom 17) (imp (atom 18) bot)))
      (imp (conj (atom 17) (imp (atom 18) bot)) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) bot)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) bot)]
      (conj (imp (atom 21) (atom 20)) (conj (imp (atom 3) (conj (atom 17) (imp (atom 18) bot)))
      (imp (conj (atom 17) (imp (atom 18) bot)) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) bot),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) bot),
       (atom 21)]
      (conj (imp (atom 21) (atom 20)) (conj (imp (atom 3) (conj (atom 17) (imp (atom 18) bot)))
      (imp (conj (atom 17) (imp (atom 18) bot)) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_26 :
    valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) bot),
       (atom 21)]
      (conj (atom 20) (conj (imp (conj (atom 3) (disj (atom 4) (disj (atom 10) (atom 15)))) (conj
      (atom 17) (imp (atom 18) bot))) (imp (conj (atom 17) (imp (atom 18) bot)) (conj (atom 3)
      (disj (atom 4) (disj (atom 10) (atom 15))))))) :=
  (.both (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.head _))) (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.both (.unpack (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.use (.head
    _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or (.head _) (.take_left (.use (.head _)))
    (.unpack (.head _) (.take_right (.use (.tail _ (.head _)))))))))))))

theorem stage_27 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 4) (atom 3)),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))) (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17)))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (conj (conj (conj (conj (conj (atom 3) (imp (atom 4) bot)) (imp (atom 10) bot)) (atom 15))
         (atom 17)) (imp (atom 18) bot)) (atom 20))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (conj (conj (imp (atom 3) bot) (imp (atom 4) bot)) (atom 17)) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 4) (atom 3)),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_33 :
    valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))) (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem stage_34 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17)))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (conj (conj (conj (conj (conj (atom 3) (imp (atom 4) bot)) (imp (atom 10) bot)) (atom 15))
         (atom 17)) (imp (atom 18) bot)) (atom 20))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_37 :
    valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (conj (conj (imp (atom 3) bot) (imp (atom 4) bot)) (atom 17)) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))

theorem stage_38 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_39 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _))))))))) (.use (.tail _ (.tail _ (.tail _ (.head
    _)))))))

theorem stage_40 :
    ¬valid
      [(conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_42 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 4) (atom 3)),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))) (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (atom 21)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (conj (conj (conj (conj (conj (conj (atom 3) (imp (atom 4) bot)) (imp (atom 10) bot)) (atom 15))
         (atom 17)) (imp (atom 18) bot)) (atom 20))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 0] rfl

theorem stage_46 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (conj (conj (conj (imp (atom 3) bot) (imp (atom 4) bot)) (atom 17)) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _))))))))))

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 4) (atom 3)),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (atom 21),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_48 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (atom 4)) (imp (atom 4) (atom 17))),
       (conj (imp (atom 10) bot) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_49 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (atom 4)) (imp (atom 4) (atom 17))),
       (conj (imp (atom 10) bot) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_50 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (atom 4)) (imp (atom 4) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_51 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (atom 10)))) (imp (disj (atom 4) (conj (atom 3)
         (atom 10))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_52 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (atom 10)))) (imp (disj (atom 4) (conj (atom 3)
         (atom 10))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_53 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7] rfl

theorem stage_54 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7] rfl

theorem stage_55 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_57 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_58 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) (imp (atom 15) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_60 :
    ¬valid
      [(imp (atom 4) (atom 3)),
       (conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (imp (atom 21) (atom 20)),
       (imp (atom 18) bot),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 8 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (atom 10)))) (imp (disj (atom 4) (conj (atom 3)
         (atom 10))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))))) (.use (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (atom 10) (imp (atom 15) bot)),
       (imp (atom 18) bot)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _))))))))) (.use (.tail _ (.tail _ (.tail _ (.head
    _)))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (conj (conj (imp (atom 3) bot) (imp (atom 4) bot)) (atom 17)) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) bot)]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))) (.use (.tail _ (.tail _
    (.tail _ (.head _)))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 17) (disj (atom 4) (conj (atom 3) (disj (atom 10) (atom 15))))) (imp (disj (atom
         4) (conj (atom 3) (disj (atom 10) (atom 15)))) (atom 17))),
       (conj (imp (atom 10) bot) (atom 15)),
       (imp (atom 18) (imp (atom 15) bot))]
      (imp (atom 3) (conj (atom 17) (imp (atom 18) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))))

theorem menu_6 :
    valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (imp (atom 18) bot),
       (conj (conj (conj (imp (atom 3) bot) (imp (atom 4) bot)) (atom 17)) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _)))))))

theorem menu_7 :
    valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (conj (imp (atom 10) bot) (atom 15)),
       (conj (conj (conj (imp (atom 3) bot) (imp (atom 4) bot)) (atom 17)) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _)))))))

theorem menu_8 :
    valid
      [(conj (atom 3) (imp (atom 4) bot)),
       (imp (atom 18) (imp (atom 15) bot)),
       (conj (conj (conj (imp (atom 3) bot) (imp (atom 4) bot)) (atom 17)) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _)))))))

end Tests.Persistence.Indiscernibles
