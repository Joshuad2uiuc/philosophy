module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Wager (008)

Two equally likely signals H and T. Within a signal an independent randomizer commits with
probability zero, one half or one. Support alone decides infinite gain. A pure comparator always
commits. No conversion or finite reward ranking is modeled.

 0  a  positive acceptance on H
 1  b  positive acceptance on T
 2  c  certain acceptance on H
 3  d  certain acceptance on T
 6  g  positive posterior probability of God given H
 7  h  positive posterior probability of God given T
21  v  signal visible
25  z  an exact proxy for the signal is visible
-/

namespace Tests.Persistence.Wager

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot))))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot))))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot))))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.head _)) (.head _) (.absurd (.head _))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.cases_on_or (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.tail _ (.head _)) (.take_left (.both (.use (.head _)) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _)
    (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.absurd (.head _))))))))))))) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.absurd (.head _)))))) (.unpack (.head _) (.unpack (.head _) (.take_right (.both (.use (.tail
    _ (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.absurd (.head _))))) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.both (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.intro_imp
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head
    _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.absurd (.head _))))))))))))) (.unpack (.head _) (.unpack (.head _) (.take_right
    (.both (.use (.tail _ (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (imp (atom 25) bot)]
      (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.take_right (.both (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _)))))) (.use (.tail _ (.head _))))) (.take_right (.both (.use
    (.head _)) (.use (.tail _ (.head _))))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot)]
      (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.absurd (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.take_right (.both (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.use (.head _))))))) (.use (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.take_right (.both
    (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.head _))))))))))))))

theorem stage_11 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.head _)) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (atom 6) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.take_left (.both (.use (.head
    _)) (.use (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.take_right (.both (.use (.head _)) (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.take_left
    (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.head _))))))))))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (atom 6) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))) :=
  counter [7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_16 :
    valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (conj (atom 6) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.head
    _))))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _))))))))

theorem stage_17 :
    ¬valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (conj (atom 6) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (conj (atom 0) (atom 1))) (conj (conj
         (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 6) bot) (atom 7))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (disj (conj (atom 2) (imp (atom 1) bot))
         (conj (atom 3) (imp (atom 0) bot))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem stage_21 :
    ¬valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (conj (atom 6) (atom 7))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(disj (atom 6) (atom 7)),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (atom 21),
       (conj (atom 6) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _))))) (.take_right (.both (.use
    (.head _)) (.use (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.take_left (.both (.use (.head _)) (.use (.tail _
    (.tail _ (.head _)))))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.head _))))))))

theorem stage_23 :
    ¬valid
      [(disj (atom 6) (atom 7)),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (atom 21),
       (conj (atom 6) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(disj (atom 6) (atom 7)),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (conj (atom 0) (atom 1))) (conj (conj
         (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 6) bot) (atom 7))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(disj (atom 6) (atom 7)),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (disj (conj (atom 2) (imp (atom 1) bot))
         (conj (atom 3) (imp (atom 0) bot))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))) (.unpack (.head _) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem stage_27 :
    ¬valid
      [(disj (atom 6) (atom 7)),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (atom 21),
       (conj (atom 6) (atom 7))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (conj (atom 6) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.head _) (.take_left (.both (.use (.head
    _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack
    (.head _) (.unpack (.head _) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.head _)
    (.unpack (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))))

theorem stage_29 :
    ¬valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot))))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (atom 6) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_31 :
    ¬valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (conj (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (conj (atom 0) (atom 1))) (conj (conj
         (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 6) bot) (atom 7))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (disj (conj (atom 2) (imp (atom 1) bot))
         (conj (atom 3) (imp (atom 0) bot))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _)))))))))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))))))))

theorem stage_33 :
    ¬valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (conj (atom 6) (atom 7))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (disj (atom 0) (atom 1)),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.cases_on_or (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _)))))
    (.take_left (.both (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))) (.use (.tail _ (.head _))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.take_right (.both
    (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _)))))) (.use (.tail _ (.head _))))) (.take_right (.both (.use
    (.head _)) (.use (.tail _ (.head _)))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (disj (atom 0) (atom 1)),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (conj (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (conj (atom 0) (atom 1))) (conj (conj
         (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 6) bot) (atom 7))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (disj (conj (atom 2) (imp (atom 1) bot))
         (conj (atom 3) (imp (atom 0) bot))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _)))))))))))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (disj (atom 0) (atom 1)),
       (imp (atom 25) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (imp (atom 25) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (disj (atom 6) (atom 7)),
       (atom 21),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (atom 6) (atom 7)),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 12 -/

theorem menu_1 :
    valid
      [(conj (atom 6) (atom 7)),
       (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot))))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.unpack (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.unpack (.head _) (.unpack (.head _) (.take_right (.both (.use
    (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))

theorem menu_2 :
    valid
      [(conj (atom 6) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot))))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _)
    (.unpack (.head _) (.unpack (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.unpack
    (.head _) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.head _) (.unpack (.head _)
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))

theorem menu_3 :
    valid
      [(disj (atom 0) (atom 1)),
       (conj (atom 6) (atom 7))]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.take_left (.both
    (.use (.head _)) (.use (.tail _ (.head _))))) (.take_right (.both (.use (.head _)) (.use
    (.tail _ (.tail _ (.head _))))))))

theorem menu_4 :
    valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (disj (conj (atom 2) (imp (atom 1) bot))
         (conj (atom 3) (imp (atom 0) bot))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _)))))))))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))))))))

theorem menu_5 :
    valid
      [(imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (disj (conj (atom 2) (imp (atom 1) bot))
         (conj (atom 3) (imp (atom 0) bot))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem menu_6 :
    valid
      [(imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))),
       (imp (atom 25) bot)]
      bot :=
  (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.use (.head _)))))))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _)))))))))))

theorem menu_7 :
    valid
      [(imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (imp (atom 25) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 1) (atom 3)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _)))))))))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.use (.head _)))))))))))) (.unpack (.head _) (.unpack (.tail
    _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))

theorem menu_8 :
    valid
      [(imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (conj (imp (atom 6) bot) (atom 7)),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.both (.use (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd (.head _)))))))))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.take_left
    (.both (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd
    (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _)
    (.use (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.absurd (.head _))))))))))))) (.unpack (.head _) (.unpack (.head _) (.take_right (.both (.use
    (.tail _ (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))

theorem menu_9 :
    valid
      [(imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (conj (imp (atom 6) bot) (atom 7)),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.take_right (.both (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))) (.use (.tail _ (.tail _ (.head _))))))
    (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _))))))))

theorem menu_10 :
    valid
      [(disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (disj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj
         (conj (atom 1) (atom 3)) (conj (imp (atom 0) bot) (imp (atom 2) bot)))) (conj (conj (atom
         0) (atom 1)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.cases_on_or (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.head _) (.take_left (.both (.use (.head
    _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.take_left
    (.both (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd (.head
    _))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.unpack (.head _) (.unpack (.head _) (.take_left (.both (.use (.head _))
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.head _) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.take_left (.both (.use (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd (.head _))))))))))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.take_left (.both (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd
    (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd
    (.head _))))))))))))) (.unpack (.head _) (.unpack (.head _) (.take_right (.both (.use (.tail _
    (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))

theorem menu_11 :
    valid
      [(disj (atom 6) (atom 7)),
       (imp (atom 21) bot),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (disj (atom 0) (atom 1)),
       (imp (atom 25) bot)]
      (disj (conj (atom 0) (atom 6)) (conj (atom 1) (atom 7))) :=
  (.cases_on_or (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _))))) (.take_left (.both (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))) (.use (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.take_right (.both (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.use (.head _)))))) (.use (.tail _ (.head _))))) (.take_right (.both
    (.use (.head _)) (.use (.tail _ (.head _)))))))

theorem menu_12 :
    valid
      [(conj (imp (atom 2) (atom 0)) (imp (atom 3) (atom 1))),
       (imp (imp (disj (atom 21) (atom 25)) bot) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
         0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))),
       (conj (conj (imp (atom 21) bot) (imp (atom 25) bot)) (disj (conj (atom 2) (imp (atom 1) bot))
         (conj (atom 3) (imp (atom 0) bot))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _)))))))))))))

end Tests.Persistence.Wager
