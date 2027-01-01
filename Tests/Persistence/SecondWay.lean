module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SecondWay (013)

A lamp is fed through a relay. Compare a live observation and cutting the left line with both
upstream feeds held fixed. The right line is a required second input or a substitute. No row
enumerates a regress.

 0  a  left lead live before cut
 1  b  right lead live
 2  c  lamp lit after cut
 3  d  relay powered after cut
11  l  lamp lit before cut
15  p  left feed wired for upstream input
16  q  right feed wired for upstream input
17  r  relay powered before cut
19  t  trace of left lead reaches a generator with no input
23  x  left lead live after cut
-/

namespace Tests.Persistence.SecondWay

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 50 -/

theorem stage_1 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))))))))

theorem stage_2 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0)]
      (imp (atom 2) bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head
    _))))))))))

theorem stage_6 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot)]
      (conj (imp (atom 2) bot) (imp (atom 15) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot),
       (atom 15)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head
    _))))))))))

theorem stage_8 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot),
       (atom 15)]
      (conj (imp (atom 2) bot) (imp (atom 15) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot),
       (atom 15)]
      (conj (imp (atom 2) bot) (atom 19)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot),
       (atom 15),
       (imp (atom 16) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head
    _))))))))))

theorem stage_11 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot),
       (atom 15),
       (imp (atom 16) bot)]
      (conj (imp (atom 2) bot) (atom 19)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (atom 15),
       (imp (atom 16) bot)]
      (imp (atom 2) bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (atom 15),
       (imp (atom 16) bot)]
      (conj (imp (atom 2) bot) (atom 19)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (atom 15),
       (imp (atom 16) bot)]
      (imp (atom 2) (conj (atom 1) (imp (atom 16) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.absurd (.head _))) (.use (.head
    _)))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))

theorem stage_15 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (atom 15)]
      (imp (atom 2) bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (atom 15)]
      (imp (atom 2) (conj (atom 1) (imp (atom 16) bot))) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 15)]
      (imp (atom 2) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 15)]
      (imp (atom 2) (conj (atom 1) (imp (atom 16) bot))) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 15)]
      (conj (imp (atom 2) (atom 1)) (imp (imp (atom 2) bot) (atom 0))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.absurd (.head _))) (.use (.head
    _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.absurd (.head _))))))))))))))))

theorem stage_20 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (atom 11),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _))))))))))

theorem stage_21 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3)))]
      (imp (atom 2) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(atom 11),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (imp (atom 2) bot) (atom 15)) (imp (atom 19)
         bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (imp (atom 1) bot) (imp (atom 23) bot)) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_25 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (atom 11),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (imp (atom 23) bot),
       (atom 2)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.use (.head _)))))))))

theorem stage_26 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))))))))

theorem stage_27 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3)))]
      (imp (atom 2) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (imp (atom 2) bot) (atom 15)) (imp (atom 19)
         bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (imp (atom 1) bot) (imp (atom 23) bot)) (atom 2))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _)))))))))))

theorem stage_31 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (imp (atom 23) bot),
       (atom 2)]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _)))))))))

theorem stage_32 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 1) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail
    _ (.head _)) (.use (.head _))))))))))

theorem stage_33 :
    ¬valid
      [(imp (atom 1) bot)]
      (imp (atom 2) bot) :=
  counter [0, 0, 7] rfl

theorem stage_34 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 1) bot),
       (atom 2)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head
    _)) (.use (.head _)))))))))

theorem stage_35 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (atom 11),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.use (.head _))))))))))

theorem stage_36 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3)))]
      (imp (atom 2) bot) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(atom 11),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (imp (atom 2) bot) (atom 15)) (imp (atom 19)
         bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (imp (atom 1) bot) (imp (atom 23) bot)) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _)))))))))))

theorem stage_40 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (atom 11),
       (imp (atom 23) bot),
       (atom 2)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _)))))))))

theorem stage_41 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot),
       (atom 15)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (imp (atom 1) bot),
       (atom 15),
       (imp (atom 16) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (atom 15),
       (imp (atom 16) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 0),
       (atom 15)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (disj (atom 0) (atom 1))) (imp (disj (atom 0) (atom 1)) (atom 17))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (atom 15)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 6 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 1) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail
    _ (.head _)) (.use (.head _))))))))))

theorem menu_2 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (imp (atom 1) bot) (imp (atom 23) bot)) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _)))))))))))

theorem menu_3 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (conj (atom 23) (atom 1))) (imp (conj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.use (.head _))))))))))

theorem menu_4 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 1) bot)]
      (imp (atom 2) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head
    _))))))))))

theorem menu_5 :
    valid
      [(conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 3) (disj (atom 23) (atom 1))) (imp (disj (atom 23) (atom 1)) (atom 3))),
       (conj (conj (imp (atom 1) bot) (imp (atom 23) bot)) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))

theorem menu_6 :
    valid
      [(atom 11),
       (conj (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 2)))),
       (conj (imp (atom 17) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 17))),
       (imp (atom 1) bot)]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.use
    (.head _)))))))))

end Tests.Persistence.SecondWay
