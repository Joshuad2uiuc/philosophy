module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Incompleteness (017)

Three evaluation points give truth values for A and B. One test accepts a formula when at least
two points endorse it. No point endorses bottom, so distribution at negation reduces to excluding
opposing acceptances. There is no arithmetic coding here.

 0  a  A at first
 1  b  A at second
 2  c  A at third
15  p  B at first
16  q  B at second
17  r  B at third
22  w  test accepts B
23  x  test accepts A
24  y  test accepts negation of A
25  z  test accepts A implies B
-/

namespace Tests.Persistence.Incompleteness

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 36 -/

theorem stage_1 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22)))]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_3 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15))]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot))]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot)),
       (conj (imp (atom 2) bot) (imp (atom 17) bot))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.tail _ (.head _)) (.use (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.use (.head _)))))))))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot)),
       (conj (imp (atom 2) bot) (imp (atom 17) bot))]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot)),
       (conj (imp (atom 2) bot) (imp (atom 17) bot))]
      (conj (imp (conj (atom 23) (atom 24)) bot) (conj (conj (atom 23) (atom 25)) (imp (atom 22)
      bot))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _))
    (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _))))) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.use (.head _))))))))))))) (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.head _) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _)))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head
    _)) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.cases_on_or (.head _) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot))]
      (conj (imp (conj (atom 23) (atom 24)) bot) (conj (conj (atom 23) (atom 25)) (imp (atom 22)
      bot))) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (atom 1)]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.use (.head _))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (atom 1)]
      (conj (imp (conj (atom 23) (atom 24)) bot) (conj (conj (atom 23) (atom 25)) (imp (atom 22)
      bot))) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (atom 1)]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (atom 1),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _))
    (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))))))))))

theorem stage_15 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (atom 1),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))
    (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head
    _)))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.cases_on_or (.head _) (.unpack (.head _)
    (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))
    (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))))))))))))))))

theorem stage_16 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (atom 0),
       (atom 1),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.use
    (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))))

theorem stage_17 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (atom 0),
       (atom 1),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _))) (.cases_on_or (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.absurd (.head
    _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))))))) (.absurd (.head _))) (.cases_on_or (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _))) (.cases_on_or (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _)))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.absurd (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.absurd (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))) (.absurd (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.use (.head _)))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd
    (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.absurd (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.absurd (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.absurd (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))))))))))))))))))))))

theorem stage_18 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (atom 0),
       (atom 1)]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.use (.head _))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (atom 0),
       (atom 1)]
      (imp (conj (atom 23) (atom 25)) (atom 22)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (atom 0),
       (atom 1)]
      (conj (imp (conj (atom 23) (atom 24)) bot) (imp (conj (conj (atom 0) (atom 1)) (atom 2))
      (imp (atom 25) (atom 22)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _
    (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.use (.head _))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))) (.intro_imp (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.absurd (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))
    (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.absurd (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.use (.head _))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.absurd (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.absurd (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.absurd
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.absurd (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.absurd (.head _))) (.cases_on_or (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))))))))))))))))

theorem stage_21 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))))))

theorem stage_22 :
    ¬valid
      []
      (imp (conj (atom 23) (atom 24)) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (conj (atom 23) (atom 25)) (imp (atom 22) bot))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (atom 23) (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))))))

theorem stage_25 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (atom 23) (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (conj (atom 23) (atom 25)) (imp (atom 22) bot))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 23) (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem stage_28 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 23) (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot)),
       (conj (imp (atom 2) bot) (imp (atom 17) bot))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (atom 1)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (conj (atom 0) (atom 15)),
       (atom 1),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (atom 0),
       (atom 1),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (imp (atom 25) (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1)
         bot) (atom 16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom
         17)))) (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))))
         (imp (disj (disj (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 1) bot) (atom
         16))) (conj (disj (imp (atom 0) bot) (atom 15)) (disj (imp (atom 2) bot) (atom 17))))
         (conj (disj (imp (atom 1) bot) (atom 16)) (disj (imp (atom 2) bot) (atom 17)))) (atom
         25))),
       (conj (imp (atom 22) (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom 17))) (conj
         (atom 16) (atom 17)))) (imp (disj (disj (conj (atom 15) (atom 16)) (conj (atom 15) (atom
         17))) (conj (atom 16) (atom 17))) (atom 22))),
       (atom 0),
       (atom 1)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

/- Assumption menu certificates · 10 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 2) bot) (imp (atom 17) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))))))

theorem menu_2 :
    valid
      [(atom 0),
       (conj (imp (atom 2) bot) (imp (atom 17) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (atom 0) (atom 15)),
       (conj (atom 1) (imp (atom 16) bot))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.cases_on_or (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _)))))))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (conj (atom 0) (atom 15)),
       (atom 1)]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.cases_on_or (.head _) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head
    _))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (atom 0),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.cases_on_or (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (atom 0),
       (conj (atom 1) (imp (atom 16) bot))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.cases_on_or (.head _)
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _))))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24))),
       (atom 0),
       (atom 1)]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.cases_on_or (.head _) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _)))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _)))))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 2) bot) (imp (atom 17) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use
    (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.use (.head _)))))))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 23) (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1)
         (atom 2)))) (imp (disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj
         (atom 1) (atom 2))) (atom 23))),
       (conj (imp (atom 24) (disj (disj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0)
         bot) (imp (atom 2) bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot)))) (imp (disj (disj
         (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 0) bot) (imp (atom 2)
         bot))) (conj (imp (atom 1) bot) (imp (atom 2) bot))) (atom 24)))]
      (imp (conj (atom 23) (atom 24)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))

end Tests.Persistence.Incompleteness
