module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · RuleFollowing (062)

Two routes begin at the value of 67 plus 57. Initially assume successor laws in each argument.
Each bit tracks agreement on a named equation. A failed equation leaves its alternative value
unspecified. Only local constraints are tested.

 0  a  speaker reports 125 for 67 plus 58
 1  b  report method reliable here
 2  c  67 plus 58 is 125
 3  d  successor of 57 is 58
 4  e  successor of 67 is 68
 5  f  successor of the value of 67 plus 57 is 125
 6  g  68 plus 57 is 125
 7  h  125 plus one is 126
 8  i  successor of 125 is 126
 9  j  one denotes the successor of zero
-/

namespace Tests.Persistence.RuleFollowing

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 50 -/

theorem stage_1 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))))]
      (atom 6) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1)]
      (atom 6) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3)]
      (atom 6) :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4)]
      (atom 6) :=
  (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))

theorem stage_5 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4)]
      (conj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0, 0] rfl

theorem stage_6 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4),
       (atom 9)]
      (atom 6) :=
  (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))

theorem stage_7 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4),
       (atom 9)]
      (conj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (atom 6) :=
  (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))

theorem stage_9 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (conj (atom 6) (atom 7)) :=
  (.both (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _))))))

theorem stage_10 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (atom 6) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_11 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (conj (atom 6) (atom 7)) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_12 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (conj (imp (atom 2) (atom 6)) (imp (atom 6) (atom 2))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))))))))

theorem stage_13 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (atom 6) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_14 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (conj (imp (atom 2) (atom 6)) (imp (atom 6) (atom 2))) :=
  counter [7, 0, 0, 7, 7, 0, 7, 7, 7, 7] rfl

theorem stage_15 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      (imp (atom 2) (atom 6)) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))

theorem stage_16 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 4),
       (atom 9),
       (atom 8)]
      (atom 6) :=
  counter [7, 0, 0, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_17 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 4),
       (atom 9),
       (atom 8)]
      (imp (atom 2) (atom 6)) :=
  counter [7, 0, 7, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_18 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 4),
       (atom 9),
       (atom 8),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  counter [7, 0, 0, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_19 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 4),
       (atom 9),
       (atom 8),
       (imp (atom 2) (atom 3))]
      (imp (atom 2) (atom 6)) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))

theorem stage_20 :
    valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))))))

theorem stage_21 :
    ¬valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6))))]
      (atom 6) :=
  counter [0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  counter [7, 7, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (imp (atom 2) bot) (imp (atom 6) bot)) (conj
         (atom 3) (atom 4))))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_24 :
    valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom 6) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.use (.head _))))))))))))

theorem stage_25 :
    ¬valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 0),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  (.curry_rule (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem stage_27 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6))))]
      (atom 6) :=
  counter [0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(atom 0),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  counter [7, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (imp (atom 2) bot) (imp (atom 6) bot)) (conj
         (atom 3) (atom 4))))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_30 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom 6) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _))))))))))))

theorem stage_31 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 0),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _))))))))))))

theorem stage_33 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  counter [7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7] rfl

theorem stage_35 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (imp (atom 2) (atom 3)),
       (atom 0),
       (atom 1),
       (atom 4)]
      (atom 6) :=
  (.curry_rule (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem stage_36 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4)]
      (atom 6) :=
  counter [7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (imp (atom 2) (atom 3)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (imp (atom 2) bot) (imp (atom 6) bot)) (conj
         (atom 3) (atom 4))))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (imp (atom 2) (atom 3)),
       (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom 6) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head
    _))))))))))))

theorem stage_40 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (imp (atom 2) (atom 3)),
       (atom 0),
       (atom 1),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4),
       (atom 9)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 1),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 7, 7, 7] rfl

theorem stage_47 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_48 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 3),
       (atom 4),
       (atom 9),
       (atom 8)]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_49 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 4),
       (atom 9),
       (atom 8)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_50 :
    ¬valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (imp (atom 9) (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7)))),
       (atom 4),
       (atom 9),
       (atom 8),
       (imp (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 7, 7, 7] rfl

/- Assumption menu certificates · 6 -/

theorem menu_1 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.use (.head _))))))))))))

theorem menu_2 :
    valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom 6) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.use (.head _))))))))))))

theorem menu_3 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (conj (imp (atom 6) (atom 5)) (imp (atom 5) (atom 6)))),
       (atom 1),
       (atom 3),
       (atom 4)]
      (atom 6) :=
  (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))

theorem menu_4 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (atom 1),
       (atom 4),
       (imp (atom 2) (atom 3))]
      (atom 6) :=
  (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))

theorem menu_5 :
    valid
      [(imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom 6) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))))))

theorem menu_6 :
    valid
      [(atom 0),
       (imp (conj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 3) (conj (imp (atom 2) (atom 5)) (imp (atom 5) (atom 2)))),
       (imp (atom 4) (imp (atom 5) (atom 6))),
       (atom 1),
       (atom 3),
       (atom 4)]
      (atom 6) :=
  (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))

end Tests.Persistence.RuleFollowing
