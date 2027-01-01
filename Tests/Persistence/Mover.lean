module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Mover (023)

Each of two descriptions of going picks one event, one power and one owner. Occasions may differ.
Removing a token removes all descriptions of it.

 0  a  first description recorded
 1  b  second description recorded
 3  d  another description survives either single record deletion
 4  e  a recorded going survives either token deletion
10  k  occasion and kind coincide
14  o  distinct owners
15  p  distinct powers
19  t  distinct event tokens
-/

namespace Tests.Persistence.Mover

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 45 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19))]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10)]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (imp (atom 19) bot)]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (imp (atom 19) bot)]
      (conj (atom 3) (imp (atom 4) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.use
    (.head _))))))))

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10)]
      (conj (atom 3) (imp (atom 4) bot)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10)]
      (imp (atom 4) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4)]
      (imp (atom 4) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15))]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15))]
      (imp (atom 4) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15))]
      (conj (atom 15) (imp (atom 14) bot)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 3) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_13 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (conj (atom 15) (imp (atom 14) bot)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_14 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 4) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_15 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 4) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (conj (atom 4) (atom 10)) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))

theorem stage_18 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 3) (atom 14)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (conj (atom 3) (imp (atom 19) bot)) (imp (atom 4) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (conj (atom 4) (atom 10)) (imp (atom 14) bot))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (atom 3)]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 3) (atom 14)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (conj (atom 3) (imp (atom 19) bot)) (imp (atom 4) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (conj (atom 4) (atom 10)) (imp (atom 14) bot))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (atom 10),
       (atom 4),
       (atom 3)]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_31 :
    ¬valid
      [(atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (atom 10),
       (atom 4),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (atom 0) (atom 1)),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 10),
       (atom 4)]
      (imp (atom 3) (atom 14)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (conj (atom 3) (imp (atom 19) bot)) (imp (atom 4) bot))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (conj (atom 4) (atom 10)) (imp (atom 14) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (atom 0) (atom 1)),
       (atom 10),
       (atom 4),
       (atom 3)]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10)]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4)]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15))]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 3) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 3))),
       (conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 14) (atom 15)),
       (imp (atom 15) (atom 19)),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (atom 19) bot),
       (atom 4)]
      bot :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.head _)) (.use (.head _))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (atom 10),
       (atom 4),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14))]
      (imp (atom 3) (atom 14)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 4))),
       (imp (conj (atom 10) (atom 19)) (atom 15)),
       (imp (conj (atom 10) (atom 15)) (atom 14)),
       (conj (conj (atom 4) (atom 10)) (imp (atom 14) bot))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.use (.head _))))))))))))))

end Tests.Persistence.Mover
