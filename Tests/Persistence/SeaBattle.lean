module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SeaBattle (044)

Sailing without wind is actual and always sampled. The three other profiles may be live and
sampled. A sample is adequate for a question when any live disagreement with actuality occurs in
the sample. This tests past fixation without choosing a theory of present truth.

 1  b  wind only live
 2  c  sailing with wind live
 3  d  neither live
23  x  wind only sampled
24  y  sailing with wind sampled
25  z  neither sampled
-/

namespace Tests.Persistence.SeaBattle

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 55 -/

theorem stage_1 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (conj (imp (atom 24) bot) (imp (atom 25) bot)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _)))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _))))))

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (conj (imp (atom 24) bot) (imp (atom 25) bot)))]
      (imp (atom 2) (atom 24)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_3 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _)))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _))))))

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot))]
      (imp (atom 2) (atom 24)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _)))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _))))))

theorem stage_6 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (imp (atom 2) (atom 24)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_7 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (conj (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1)
      (atom 2)) (disj (atom 23) (atom 24)))) (imp (atom 2) (atom 24))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _)))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (imp (atom 3) (atom 25)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (atom 24)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _)))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (atom 24)))]
      (imp (atom 3) (atom 25)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (atom 23),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (atom 24)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.take_left (.use (.tail _ (.tail _ (.head _)))))) (.intro_imp (.take_left
    (.use (.tail _ (.tail _ (.head _)))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (atom 23),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (atom 24)))]
      (imp (atom 3) (atom 25)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_13 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (atom 23),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.take_left (.use (.tail _ (.tail _ (.head _)))))) (.intro_imp (.take_left
    (.use (.tail _ (.tail _ (.head _)))))))

theorem stage_14 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (atom 23),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))))]
      (imp (atom 3) (atom 25)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))

theorem stage_15 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (atom 23),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))))]
      (conj (imp (atom 1) (atom 23)) (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25)))) :=
  (.both (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _)))))))))

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))))]
      (conj (imp (atom 1) (atom 23)) (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25)))]
      (conj (imp (atom 1) (atom 23)) (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25)))]
      (conj (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1)
      (atom 2)) (disj (atom 23) (atom 24)))) (imp (atom 2) (atom 24))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25))),
       (imp (atom 1) (disj (atom 23) (atom 24)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25))),
       (imp (atom 1) (disj (atom 23) (atom 24)))]
      (conj (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1)
      (atom 2)) (disj (atom 23) (atom 24)))) (imp (atom 2) (atom 24))) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24)))]
      (conj (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1)
      (atom 2)) (disj (atom 23) (atom 24)))) (imp (atom 2) (atom 24))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.take_right (.use (.head _)))))))

theorem stage_26 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1)
      (atom 2)) (disj (atom 23) (atom 24)))) (imp (atom 2) (atom 24))) :=
  (.both (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.take_right (.use (.head _))))))) (.use
    (.tail _ (.head _))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (conj (conj (conj (conj (conj (atom 1) (imp (atom 2) bot)) (atom 3)) (atom 23)) (imp (atom 24)
         bot)) (imp (atom 25) bot))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (disj (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot))) (conj (atom
         25) (imp (atom 3) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (conj (conj (conj (conj (conj (atom 1) (imp (atom 2) bot)) (atom 3)) (atom 23)) (imp (atom 24)
         bot)) (imp (atom 25) bot))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (disj (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot))) (conj (atom
         25) (imp (atom 3) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_35 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25))),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))) (.step (.tail _ (.head
    _)) (.head _) (.take_right (.use (.head _))))))))

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3))))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25))),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.unpack (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.head _)) (.head _) (.take_right
    (.use (.head _))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (conj (conj (conj (conj (atom 1) (imp (atom 2) bot)) (atom 3)) (atom 23)) (imp (atom 24)
         bot)) (imp (atom 25) bot))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_39 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (disj (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot))) (conj (atom
         25) (imp (atom 3) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25))),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    valid
      [(conj (atom 23) (conj (imp (atom 24) bot) (imp (atom 25) bot)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.take_left (.use (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.take_left (.use (.head _))))))

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (conj (imp (atom 24) bot) (imp (atom 25) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_43 :
    ¬valid
      []
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))),
       (conj (conj (conj (conj (conj (atom 1) (imp (atom 2) bot)) (atom 3)) (atom 23)) (imp (atom 24)
         bot)) (imp (atom 25) bot))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_46 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))),
       (disj (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot))) (conj (atom
         25) (imp (atom 3) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (atom 23) (imp (atom 25) bot)),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (atom 24)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (atom 23),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (atom 24)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (atom 23),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 3)
         (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25))),
       (imp (atom 1) (disj (atom 23) (atom 24)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 8 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 2) (atom 24)) (imp (atom 3) (atom 25))),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.unpack (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.head _)) (.head _) (.take_right
    (.use (.head _))))))))

theorem menu_2 :
    valid
      [(imp (atom 2) (atom 24)),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.take_right (.use (.head _)))))))

theorem menu_3 :
    valid
      [(conj (atom 23) (conj (imp (atom 24) bot) (imp (atom 25) bot)))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.take_left (.use (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.take_left (.use (.head _))))))

theorem menu_4 :
    valid
      [(conj (atom 23) (imp (atom 25) bot))]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.take_left (.use (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.take_left (.use (.head _))))))

theorem menu_5 :
    valid
      [(atom 23)]
      (conj (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))) (imp (disj (atom 1) (atom
      2)) (disj (atom 23) (atom 24)))) :=
  (.both (.intro_imp (.take_left (.use (.tail _ (.head _))))) (.intro_imp (.take_left (.use (.tail
    _ (.head _))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 1) (disj (atom 23) (atom 24))),
       (disj (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot))) (conj (atom
         25) (imp (atom 3) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (disj (atom 1) (atom 3)) (disj (atom 23) (atom 25))),
       (disj (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot))) (conj (atom
         25) (imp (atom 3) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 23) (atom 1)) (conj (imp (atom 24) (atom 2)) (imp (atom 25) (atom 3)))),
       (imp (atom 2) (atom 24)),
       (disj (disj (conj (atom 23) (imp (atom 1) bot)) (conj (atom 24) (imp (atom 2) bot))) (conj (atom
         25) (imp (atom 3) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

end Tests.Persistence.SeaBattle
