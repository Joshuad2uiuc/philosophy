module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SkepticalTrilemma (060)

E denotes emanations and P denotes pores. The challenged demonstration uses E and a conditional. P
may have separate direct warrant. Test simultaneous equations first, then constrain how credit can
begin.

 0  a  E true
 1  b  conditional from E to P true
 2  c  P true
 3  d  independent warrant for E
 4  e  independent warrant for conditional
 5  f  conditional may borrow support from P
 6  g  independent direct warrant for P
 7  h  conditional credited
 8  i  P credited
-/

namespace Tests.Persistence.SkepticalTrilemma

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 57 -/

theorem stage_1 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      (atom 2) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      (atom 8) :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      (imp (atom 8) bot) :=
  counter [7, 7, 7, 7, 0, 7, 0, 7, 7] rfl

theorem stage_4 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      (imp (atom 8) bot) :=
  counter [7, 0, 0, 7, 0, 7, 0, 7, 7] rfl

theorem stage_6 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      (imp (atom 8) bot) :=
  counter [7, 7, 7, 7, 0, 7, 0, 7, 7] rfl

theorem stage_8 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (imp (atom 8) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _))))))))))))

theorem stage_10 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (imp (atom 8) bot) :=
  counter [7, 7, 7, 7, 7, 7, 0, 7, 7] rfl

theorem stage_12 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (atom 8) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_13 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      (atom 2) :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))))))))

theorem stage_14 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      (atom 8) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))))))

theorem stage_15 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      (atom 2) :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))

theorem stage_16 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      (atom 8) :=
  counter [7, 7, 7, 0, 7, 7, 0, 7, 0] rfl

theorem stage_17 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      (atom 2) :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))

theorem stage_18 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      (atom 8) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _)))))

theorem stage_19 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      (conj (atom 3) (atom 7)) :=
  counter [7, 7, 7, 0, 7, 7, 7, 7, 7] rfl

theorem stage_20 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4),
       (atom 3)]
      (atom 2) :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))

theorem stage_21 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4),
       (atom 3)]
      (conj (atom 3) (atom 7)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head
    _))))))

theorem stage_22 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (imp (atom 4) bot),
       (atom 3)]
      (atom 2) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem stage_23 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (imp (atom 4) bot),
       (atom 3)]
      (conj (atom 3) (atom 7)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))

theorem stage_24 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (imp (atom 4) bot),
       (atom 3)]
      (conj (atom 3) (atom 4)) :=
  counter [7, 7, 7, 7, 0, 7, 7, 7, 7] rfl

theorem stage_25 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      (atom 2) :=
  (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))

theorem stage_26 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      (atom 2) :=
  counter [7, 7, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (atom 3)) (conj (atom 5) (conj (imp (atom 4)
         bot) (conj (imp (atom 6) bot) (imp (atom 8) bot))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_30 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot)]
      (atom 2) :=
  (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))

theorem stage_32 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot)]
      (atom 2) :=
  counter [7, 7, 0, 7, 0, 7, 0] rfl

theorem stage_34 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (atom 3)) (conj (atom 5) (conj (imp (atom 4)
         bot) (conj (imp (atom 6) bot) (imp (atom 8) bot))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_35 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _
    (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))

theorem stage_36 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_37 :
    valid
      [(imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 6),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      (atom 2) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem stage_38 :
    ¬valid
      [(imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    valid
      [(atom 6),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      (atom 2) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))))

theorem stage_40 :
    ¬valid
      [(imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (atom 3)) (conj (atom 5) (conj (imp (atom 4)
         bot) (conj (imp (atom 6) bot) (imp (atom 8) bot))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_41 :
    valid
      [(imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_42 :
    ¬valid
      [(imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 6),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_43 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot)]
      (atom 2) :=
  (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))

theorem stage_44 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (atom 3)) (conj (atom 5) (conj (imp (atom 4)
         bot) (conj (imp (atom 6) bot) (imp (atom 8) bot))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_46 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.head _) (.use (.head _))))))))))))

theorem stage_47 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8)))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (imp (atom 4) bot),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6)))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 3),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 0, 7, 7] rfl

theorem stage_54 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (imp (atom 6) bot),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 0, 7, 7, 0, 7, 0] rfl

theorem stage_55 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 0, 7, 7, 7, 7, 7] rfl

theorem stage_56 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (atom 4),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 7, 7] rfl

theorem stage_57 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 5),
       (atom 6),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (imp (atom 4) bot),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 7, 7, 7] rfl

/- Assumption menu certificates · 11 -/

theorem menu_1 :
    valid
      [(atom 6),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      (atom 2) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.unpack (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail
    _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_4 :
    valid
      [(atom 3),
       (atom 4),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 8) (disj (atom 6) (conj (atom 3) (atom 7)))) (imp (disj (atom 6) (conj (atom 3)
         (atom 7))) (atom 8))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      (atom 2) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.use (.head _))))))))))))

theorem menu_5 :
    valid
      [(atom 3),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_7 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 2))]
      (atom 2) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))

theorem menu_8 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_9 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_10 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 4),
       (conj (imp (atom 7) (disj (atom 4) (conj (atom 5) (atom 8)))) (imp (disj (atom 4) (conj (atom 5)
         (atom 8))) (atom 7))),
       (conj (imp (atom 7) (atom 1)) (imp (atom 8) (atom 2)))]
      (atom 2) :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))

theorem menu_11 :
    valid
      [(atom 0),
       (imp (disj (atom 7) (atom 8)) (disj (atom 4) (atom 6))),
       (conj (atom 8) (conj (imp (atom 4) bot) (imp (atom 6) bot)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

end Tests.Persistence.SkepticalTrilemma
