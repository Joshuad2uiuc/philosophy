module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ThirdMan (042)

The first Form already explains A and B. Two prospective surveys pair A with that Form. A further
cumulative successor includes both particulars and all earlier Forms along its own route. This
bounds the test at two additional surveys.

 1  b  left candidate includes B
 2  c  right candidate includes B
 4  e  first Form qualifies for survey
11  l  left survey properly joins A and first Form
17  r  right survey properly joins A and first Form
23  x  left route has a further cumulative successor
24  y  right route has a further cumulative successor
-/

namespace Tests.Persistence.ThirdMan

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 50 -/

theorem stage_1 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.take_left (.both (.use (.tail _ (.head _))) (.use (.head _))))))))))))

theorem stage_2 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2))))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.take_left (.both (.use (.tail _ (.head _))) (.use (.head _)))) (.take_right (.both (.use
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem stage_4 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2))) :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot)]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.take_left (.both (.use (.tail _ (.head _))) (.use (.head _)))) (.take_right (.both (.use
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem stage_6 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot)]
      (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2))) :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot)]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (imp (atom 11) (imp (atom 1) (atom 23)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step
    (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.take_left (.use
    (.head _))))) (.take_right (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.use (.head _))))))))))))))

theorem stage_9 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (imp (atom 11) (imp (atom 1) (atom 23)))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.take_left (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.take_right (.use (.head
    _)))))))))))))))))

theorem stage_11 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.head _) (.take_left (.use
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.take_right
    (.use (.head _)))))))))))))))

theorem stage_12 :
    ¬valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.take_left (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.take_right (.use
    (.head _))))))))))))

theorem stage_17 :
    valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.take_right (.use
    (.head _))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (conj (imp (disj (atom 23) (atom 24)) (atom 4)) (imp (atom 4) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.take_right (.use (.head _))))))))))))

theorem stage_21 :
    valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (atom 4),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.take_left (.both (.use (.tail _ (.head _))) (.use (.head _))))))))))))

theorem stage_22 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2))))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(atom 4),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (conj (conj (conj (conj (atom 4) (atom 11)) (atom 17)) (atom 1)) (imp (atom 2) bot)) (atom
         23))]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_25 :
    valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head
    _)) (.use (.head _))))))))

theorem stage_26 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (atom 4),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      bot :=
  counter [0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (atom 4),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.take_left (.both (.use (.tail _ (.head _))) (.use (.head
    _))))))))))))

theorem stage_28 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (conj (conj (conj (conj (conj (atom 4) (atom 11)) (atom 17)) (atom 1)) (imp (atom 2) bot)) (atom
         23))]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_30 :
    valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use
    (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.use (.head _))))))))

theorem stage_31 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (atom 4),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      bot :=
  counter [0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (atom 4),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.take_right (.both (.use
    (.head _)) (.use (.tail _ (.head _)))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2))))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(atom 4),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.take_right (.both (.use (.head _)) (.use (.tail _ (.head
    _)))))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (conj (conj (conj (conj (atom 4) (atom 11)) (atom 17)) (atom 1)) (imp (atom 2) bot)) (atom
         23))]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _)))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head
    _))))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (atom 4),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (atom 4)]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.take_left (.both (.use (.tail _ (.head _))) (.use (.head
    _)))) (.take_right (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))))))

theorem stage_39 :
    ¬valid
      [(atom 4)]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (atom 4)]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      bot :=
  counter [0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot)]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (imp (atom 11) (imp (atom 1) (atom 23)))]
      bot :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_47 :
    ¬valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      bot :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      bot :=
  counter [0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (conj (atom 1) (atom 2)) bot),
       (conj (imp (atom 11) (imp (atom 1) (atom 23))) (imp (atom 17) (imp (atom 2) (atom 24)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 12 -/

theorem menu_1 :
    valid
      [(atom 4),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.take_right (.both (.use (.head _)) (.use (.tail _ (.head
    _)))))))))

theorem menu_2 :
    valid
      [(atom 4),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head
    _)) (.use (.head _))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (conj (imp (atom 1) (atom 11)) (imp (atom 2) (atom 17))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use
    (.head _))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use
    (.head _))))))))

theorem menu_5 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.take_left (.both
    (.use (.tail _ (.head _))) (.use (.head _)))) (.take_right (.both (.use (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem menu_6 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (imp (atom 4) (disj (atom 1) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.take_left (.both
    (.use (.tail _ (.head _))) (.use (.head _)))) (.take_right (.both (.use (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem menu_7 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.take_left
    (.both (.use (.tail _ (.head _))) (.use (.head _))))))))))))

theorem menu_8 :
    valid
      [(atom 4),
       (conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2))),
       (imp (conj (atom 1) (atom 2)) bot)]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))))))))

theorem menu_9 :
    valid
      [(conj (conj (imp (atom 11) (atom 4)) (imp (atom 4) (atom 11))) (conj (imp (atom 17) (atom 4)) (imp
         (atom 4) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head
    _)) (.use (.head _))))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (imp (atom 4) (disj (atom 1) (atom 2))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use
    (.head _))))))))

theorem menu_11 :
    valid
      [(atom 4),
       (conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 11) (atom 1)) (imp (atom 17) (atom 2)))]
      (disj (conj (atom 11) (atom 1)) (conj (atom 17) (atom 2))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_left (.both
    (.use (.tail _ (.head _))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.take_right (.both (.use (.tail _ (.head _))) (.use (.head _)))))))))

theorem menu_12 :
    valid
      [(conj (imp (disj (atom 11) (atom 17)) (atom 4)) (imp (atom 4) (disj (atom 11) (atom 17)))),
       (conj (imp (atom 23) (conj (atom 11) (atom 1))) (imp (atom 24) (conj (atom 17) (atom 2)))),
       (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head
    _)) (.use (.head _))))))))

end Tests.Persistence.ThirdMan
