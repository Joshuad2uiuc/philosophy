module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · IsOught (005)

A valid promise was made when performance was possible. At its deadline performance is impossible
through accident or deliberate evasion. Alternative repair remains possible. The rules below are
candidate standards.

 0  a  can perform now
 1  b  blame for earlier disabling
 2  c  promisee retains claim
 3  d  disabling was deliberate
 5  f  performance forbidden
14  o  performance due now
17  r  repair due
18  s  promisee has released claim
-/

namespace Tests.Persistence.IsOught

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 57 -/

theorem stage_1 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot)]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_2 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot)]
      (conj (imp (atom 14) bot) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3)]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_4 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3)]
      (conj (imp (atom 14) bot) (atom 5)) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_6 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (imp (atom 14) bot) (atom 5)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 1)) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _)))))

theorem stage_8 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (conj (atom 2) (imp (atom 0) bot)) (atom 1)) (atom 17))]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_10 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (conj (atom 2) (imp (atom 0) bot)) (atom 1)) (atom 17))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))))))))))

theorem stage_11 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (conj (atom 2) (imp (atom 0) bot)) (atom 1)) (atom 17))]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_12 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (conj (atom 2) (imp (atom 0) bot)) (atom 1)) (atom 17))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_14 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _))))))))

theorem stage_15 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_16 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))

theorem stage_17 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      (imp (atom 14) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_19 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3)]
      (imp (atom 14) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3)]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_21 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      (imp (atom 14) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      (conj (conj (imp (atom 14) bot) (atom 2)) (atom 17)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_23 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      (conj (conj (atom 14) (atom 1)) (atom 17)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.head _)) (.use (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))) (.unpack (.tail _
    (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))

theorem stage_24 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (atom 18),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      (imp (atom 14) bot) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (atom 18),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      (conj (conj (atom 14) (atom 1)) (atom 17)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    valid
      [(imp (atom 14) (atom 0)),
       (imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot)]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _)))))

theorem stage_27 :
    ¬valid
      [(imp (atom 14) (atom 0))]
      (imp (atom 14) bot) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot)]
      (imp (atom 14) bot) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 14) (atom 0)),
       (conj (conj (atom 2) (imp (atom 0) bot)) (conj (conj (imp (atom 14) bot) (imp (atom 5) bot)) (atom
         17)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(imp (atom 14) (atom 0)),
       (conj (conj (atom 3) (imp (atom 0) bot)) (atom 14))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))

theorem stage_31 :
    valid
      [(imp (atom 14) (atom 0)),
       (imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot),
       (atom 14)]
      bot :=
  (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))

theorem stage_32 :
    valid
      [(imp (atom 14) (atom 0)),
       (imp (conj (atom 2) (atom 3)) (atom 14)),
       (imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot)]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))

theorem stage_33 :
    ¬valid
      [(imp (atom 14) (atom 0)),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      (imp (atom 14) bot) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot)]
      (imp (atom 14) bot) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(imp (atom 14) (atom 0)),
       (imp (conj (atom 2) (atom 3)) (atom 14)),
       (conj (conj (atom 2) (imp (atom 0) bot)) (conj (conj (imp (atom 14) bot) (imp (atom 5) bot)) (atom
         17)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    valid
      [(imp (atom 14) (atom 0)),
       (imp (conj (atom 2) (atom 3)) (atom 14)),
       (conj (conj (atom 3) (imp (atom 0) bot)) (atom 14))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))))

theorem stage_37 :
    valid
      [(imp (atom 14) (atom 0)),
       (imp (conj (atom 2) (atom 3)) (atom 14)),
       (imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (atom 14)]
      bot :=
  (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))

theorem stage_38 :
    valid
      [(imp (atom 14) (atom 0)),
       (imp (atom 0) bot)]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _)))))

theorem stage_39 :
    ¬valid
      [(imp (atom 0) bot)]
      (imp (atom 14) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    valid
      [(imp (atom 14) (atom 0)),
       (imp (atom 0) bot),
       (atom 14)]
      bot :=
  (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))))

theorem stage_41 :
    valid
      [(conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 0) bot),
       (imp (atom 18) bot),
       (imp (atom 3) bot)]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot))]
      (imp (atom 14) bot) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 0) bot),
       (imp (atom 18) bot),
       (imp (atom 3) bot)]
      (imp (atom 14) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (conj (atom 2) (imp (atom 0) bot)) (conj (conj (imp (atom 14) bot) (imp (atom 5) bot)) (atom
         17)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_45 :
    valid
      [(conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (conj (atom 3) (imp (atom 0) bot)) (atom 14))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))

theorem stage_46 :
    valid
      [(conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 0) bot),
       (imp (atom 18) bot),
       (imp (atom 3) bot),
       (atom 14)]
      bot :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))

theorem stage_47 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3)]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      bot :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (atom 3),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (conj (atom 2) (imp (atom 0) bot)) (atom 1)) (atom 17))]
      bot :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_51 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (conj (atom 2) (imp (atom 0) bot)) (atom 1)) (atom 17))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (imp (atom 3) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_53 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_54 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_55 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3)]
      bot :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_56 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      bot :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_57 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (atom 18),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 14) (imp (atom 5) bot)),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (imp (atom 0) bot)) (atom 17)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 6 -/

theorem menu_1 :
    valid
      [(imp (atom 0) bot),
       (imp (atom 14) (atom 0))]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))))

theorem menu_2 :
    valid
      [(imp (atom 14) (atom 0)),
       (conj (conj (atom 3) (imp (atom 0) bot)) (atom 14))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))

theorem menu_3 :
    valid
      [(imp (atom 0) bot),
       (imp (atom 3) bot),
       (conj (conj (atom 3) (imp (atom 0) bot)) (atom 14))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))

theorem menu_4 :
    valid
      [(imp (atom 0) bot),
       (imp (atom 14) (disj (atom 0) (atom 3))),
       (imp (atom 3) bot)]
      (imp (atom 14) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))

theorem menu_5 :
    valid
      [(imp (atom 3) bot),
       (conj (conj (atom 3) (imp (atom 0) bot)) (atom 14))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))

theorem menu_6 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 2) (imp (atom 18) bot)) (imp (imp (atom 18) bot) (atom 2))),
       (imp (atom 18) bot),
       (imp (atom 14) (atom 0)),
       (atom 3),
       (imp (conj (atom 2) (atom 3)) (atom 14))]
      bot :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _)))))))))

end Tests.Persistence.IsOught
