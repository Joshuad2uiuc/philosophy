module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Euthyphro (012)

Two gods reconsider one previously approved act from no votes. Each has a possible independent
motive and can defer to the other. When present, a collective veto prevents both votes throughout.
Round two expression requires motivation and no veto. Two rounds test regeneration of public
approval only.

 0  a  A independently motivated
 1  b  B independently motivated
 3  d  deference can use private motives
15  p  A votes in round one
16  q  B votes in round one
17  r  A reports independent motive
21  v  veto in force
23  x  A motivated in round two
24  y  B motivated in round two
-/

namespace Tests.Persistence.Euthyphro

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 59 -/

theorem stage_1 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 17) (atom 0))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 17) (atom 0))]
      (conj (atom 23) (atom 24)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 17) (atom 0))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 7] rfl

theorem stage_7 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 17) (atom 0))]
      (conj (atom 23) (atom 24)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.head _)) (.two_rules (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _)))))))))))

theorem stage_8 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 17) (atom 0))]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17)]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_16 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot)]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 17) (atom 0))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_18 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 17) (atom 0))]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _)))))))))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem stage_19 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 17) (atom 0))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_20 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 17) (atom 0))]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _)))))))))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem stage_21 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_22 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot)]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 0) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.tail
    _ (.tail _ (.tail _ (.head _))))))

theorem stage_24 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 0) bot)]
      (conj (conj (atom 23) (atom 24)) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 0) bot)]
      (conj (imp (atom 23) bot) (imp (atom 24) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head _))))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.head _) (.use (.head _)))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 1),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 0) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_27 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 1),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 0) bot)]
      (conj (imp (atom 23) bot) (imp (atom 24) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_28 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 21) bot),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_29 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24))))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_30 :
    ¬valid
      [(imp (atom 3) bot),
       (imp (atom 21) bot),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (atom 21)) (conj (conj (imp (atom 15) bot) (imp
         (atom 16) bot)) (conj (atom 23) (imp (atom 24) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_32 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (disj (atom 23) (atom 24)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.use (.head _))))))))))))))))

theorem stage_33 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 21) bot),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 3) bot),
       (imp (atom 21) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_35 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 3) bot),
       (imp (atom 21) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (atom 21)) (conj (conj (imp (atom 15) bot) (imp
         (atom 16) bot)) (conj (atom 23) (imp (atom 24) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_38 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (disj (atom 23) (atom 24)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head
    _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.use (.head _))))))))))))))

theorem stage_39 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 3) bot),
       (imp (atom 21) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (imp (atom 0) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.tail _ (.tail _ (.head _)))))

theorem stage_41 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_42 :
    valid
      [(imp (atom 1) bot),
       (imp (atom 0) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.use (.tail _ (.head _))) (.use (.head _)))

theorem stage_43 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (atom 21)) (conj (conj (imp (atom 15) bot) (imp
         (atom 16) bot)) (conj (atom 23) (imp (atom 24) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_44 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (disj (atom 23) (atom 24)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _))))))))))))))

theorem stage_45 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (imp (atom 0) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 17) (atom 0))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 17) (atom 0))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 7] rfl

theorem stage_51 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (atom 21),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (atom 17)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (atom 3),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 17) (atom 0))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_56 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 17) (atom 0))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_57 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_58 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (imp (atom 1) bot),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 0) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 3) bot),
       (atom 1),
       (atom 17),
       (imp (atom 21) bot),
       (imp (atom 0) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 9 -/

theorem menu_1 :
    valid
      [(atom 17),
       (imp (atom 17) (atom 0)),
       (imp (atom 0) bot)]
      bot :=
  (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_2 :
    valid
      [(imp (atom 1) bot),
       (imp (atom 0) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.use (.tail _ (.head _))) (.use (.head _)))

theorem menu_3 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (imp (atom 1) bot),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (disj (atom 23) (atom 24)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head
    _))))))))))))))

theorem menu_4 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (imp (atom 21) bot),
       (conj (imp (atom 15) bot) (imp (atom 16) bot))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.use (.head _)))))))))))

theorem menu_5 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (imp (atom 21) bot),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (atom 17),
       (imp (atom 17) (atom 0))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))))))

theorem menu_6 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (imp (atom 21) bot),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (atom 1)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))

theorem menu_7 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (imp (atom 1) bot),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (disj (atom 23) (atom 24)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.use (.head _))))))))))))))))

theorem menu_8 :
    valid
      [(conj (conj (imp (atom 15) (conj (atom 0) (imp (atom 21) bot))) (imp (conj (atom 0) (imp (atom 21)
         bot)) (atom 15))) (conj (imp (atom 16) (conj (atom 1) (imp (atom 21) bot))) (imp (conj
         (atom 1) (imp (atom 21) bot)) (atom 16)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (disj (atom 23) (atom 24)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.use (.head _))))))))))))))))

theorem menu_9 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (disj (atom 16) (conj (atom 3) (atom 1))))) (imp (disj
         (atom 0) (disj (atom 16) (conj (atom 3) (atom 1)))) (atom 23))) (conj (imp (atom 24)
         (disj (atom 1) (disj (atom 15) (conj (atom 3) (atom 0))))) (imp (disj (atom 1) (disj
         (atom 15) (conj (atom 3) (atom 0)))) (atom 24)))),
       (conj (imp (atom 15) bot) (imp (atom 16) bot)),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (disj (atom 23) (atom 24)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _))))))))))))))

end Tests.Persistence.Euthyphro
