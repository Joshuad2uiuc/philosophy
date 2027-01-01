module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · RingOfGyges (094)

Serving earns no extra reward. Self-command after refusal is lower or equal. Secret refusal either
ties or frees time for study. Compare city-trained and self-taught philosophers with no other
source of duty in view.

 3  d  an unpaid educational debt obtains
 4  e  the city educated this philosopher
 6  g  declining leaves more time for study
 7  h  declining leaves less self-command than serving
10  k  the philosopher has served one full rotation already
14  o  serving now is obligatory
17  r  refusal is among the best choices
19  t  the philosopher's turn has arrived
-/

namespace Tests.Persistence.RingOfGyges

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 54 -/

theorem stage_1 :
    ¬valid
      [(atom 4),
       (atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (imp (atom 6) bot),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_2 :
    ¬valid
      [(atom 4),
       (atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (atom 6),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (atom 6),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (atom 6),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      (imp (atom 17) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      (imp (atom 17) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (atom 17) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (conj (atom 14) (imp (atom 6) bot)) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head
    _))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))))))))

theorem stage_10 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_11 :
    valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (conj (atom 14) (imp (atom 6) bot)) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _))) (.step (.head _)
    (.tail _ (.head _)) (.use (.head _))))))))))))))))

theorem stage_12 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (conj (atom 4) (atom 19)) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_13 :
    valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head _))) (.step (.head _) (.tail _
    (.head _)) (.use (.head _)))))))))))))))

theorem stage_14 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot)]
      (imp (conj (atom 4) (atom 19)) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_15 :
    valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot),
       (imp (atom 10) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head _))) (.step (.head _) (.tail _
    (.head _)) (.use (.head _)))))))))))))))

theorem stage_16 :
    valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot),
       (imp (atom 10) bot)]
      (imp (conj (atom 4) (atom 19)) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.use (.head _))) (.step (.head _) (.tail _ (.head _))
    (.use (.head _))))))))))))))))))

theorem stage_17 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot),
       (imp (atom 10) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.use (.head _))) (.step (.head _) (.tail _ (.head _)) (.use
    (.head _)))))))))))))))

theorem stage_18 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot),
       (imp (atom 10) bot)]
      (imp (conj (atom 4) (atom 19)) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use
    (.head _))) (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))))))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 10) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 10) bot)]
      (imp (conj (atom 4) (atom 19)) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17))),
       (imp (atom 10) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))))))))

theorem stage_22 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17))),
       (imp (atom 10) bot)]
      (imp (conj (atom 4) (atom 19)) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _)))))))))))))))))

theorem stage_23 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17))),
       (imp (atom 10) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))

theorem stage_24 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17))),
       (imp (atom 10) bot)]
      (imp (conj (atom 4) (atom 19)) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))))))))))))))

theorem stage_25 :
    valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (atom 4),
       (atom 19),
       (imp (atom 7) bot),
       (imp (atom 6) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.use (.head
    _))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(atom 4),
       (atom 19),
       (imp (atom 7) bot),
       (imp (atom 6) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (conj (conj (atom 4) (atom 19)) (conj (atom 14) (imp (atom 7) bot)))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (atom 4),
       (atom 19),
       (imp (atom 7) bot),
       (imp (atom 6) bot),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(atom 4),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (atom 19),
       (imp (atom 7) bot),
       (imp (atom 6) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.use (.head
    _))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))))))

theorem stage_32 :
    ¬valid
      [(atom 4),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(atom 19),
       (imp (atom 7) bot),
       (imp (atom 6) bot)]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(atom 4),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (conj (conj (atom 4) (atom 19)) (conj (atom 14) (imp (atom 7) bot)))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    valid
      [(atom 4),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem stage_36 :
    ¬valid
      [(atom 4),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (atom 19),
       (imp (atom 7) bot),
       (imp (atom 6) bot),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_39 :
    valid
      [(conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (conj (atom 4) (atom 19)) (conj (atom 14) (imp (atom 7) bot)))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.use (.head _))))))))))

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17))),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(atom 4),
       (atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (imp (atom 6) bot),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(atom 4),
       (atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (atom 6),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (atom 6),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot)]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_50 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot),
       (imp (atom 10) bot)]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 6) bot),
       (imp (atom 10) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (imp (atom 10) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 7) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17))),
       (imp (atom 10) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17))),
       (imp (atom 10) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 8 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 17) (conj (imp (atom 7) bot) (imp (atom 14) bot))) (imp (conj (imp (atom 7) bot)
         (imp (atom 14) bot)) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(imp (atom 6) bot),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17)))]
      (imp (atom 14) (imp (atom 17) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _)))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 6) bot),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (imp (atom 6) bot),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 3) (conj (atom 4) (imp (atom 10) bot))) (imp (conj (atom 4) (imp (atom 10) bot))
         (atom 3))),
       (conj (imp (atom 14) (conj (atom 3) (atom 19))) (imp (conj (atom 3) (atom 19)) (atom 14))),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))

theorem menu_7 :
    valid
      [(atom 4),
       (imp (atom 6) bot),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_8 :
    valid
      [(atom 4),
       (conj (imp (atom 17) (conj (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot)))) (imp (conj
         (imp (atom 7) bot) (disj (atom 6) (imp (atom 14) bot))) (atom 17))),
       (conj (imp (atom 4) bot) (conj (atom 19) (atom 14)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

end Tests.Persistence.RingOfGyges
