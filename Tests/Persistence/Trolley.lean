module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Trolley (081)

A five-for-one loop switch with identical trolley outcomes. One route borrows a third party’s nail
file, the other coerces them. Each access act occurs only on its own hypothetical route. Extra
harms are nonfatal. Authorization concerns access alone.

 2  c  coercion authorized
 3  d  intervener is driver
 5  f  file use authorized
10  k  role rule favors switching
18  s  file use infringes a stringent interest
19  t  coercion infringes a stringent interest
20  u  file route permitted
21  v  coercive route permitted
-/

namespace Tests.Persistence.Trolley

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10)))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19))]
      (conj (atom 20) (conj (imp (atom 21) bot) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      (conj (atom 20) (conj (imp (atom 21) bot) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      (conj (conj (atom 20) (imp (atom 21) bot)) (imp (atom 10) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))

theorem stage_10 :
    ¬valid
      [(imp (atom 5) bot),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_11 :
    ¬valid
      [(imp (atom 5) bot),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      (conj (conj (atom 20) (imp (atom 21) bot)) (imp (atom 10) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_12 :
    valid
      [(imp (atom 5) bot),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      (conj (conj (atom 20) (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21)))) (imp (atom
      10) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.both (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.cases_on_or (.head _) (.use (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))

theorem stage_13 :
    ¬valid
      [(imp (atom 5) bot),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (atom 19),
       (imp (atom 3) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(imp (atom 5) bot),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (atom 19),
       (imp (atom 3) bot)]
      (conj (conj (atom 20) (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21)))) (imp (atom
      10) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (atom 19),
       (imp (atom 3) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_16 :
    valid
      [(atom 5),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (atom 19),
       (imp (atom 3) bot)]
      (conj (conj (atom 20) (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21)))) (imp (atom
      10) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.both (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.head _) (.use (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd (.head
    _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))

theorem stage_17 :
    valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.use (.head _))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21)))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (conj (conj (imp (atom 5) bot) (imp (atom 2) bot)) (conj (imp (atom 18) bot) (atom 19)))
         (conj (atom 20) (imp (atom 21) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (conj (imp (atom 2) bot) (atom 19)) (atom 21))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.use (.head _)))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.head _) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21)))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (conj (conj (imp (atom 5) bot) (imp (atom 2) bot)) (conj (imp (atom 18) bot) (atom 19)))
         (conj (atom 20) (imp (atom 21) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (conj (imp (atom 2) bot) (atom 19)) (atom 21))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.use (.head _))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (imp (atom 18) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.head _) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10)))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (conj (conj (imp (atom 5) bot) (imp (atom 2) bot)) (conj (imp (atom 18) bot) (atom 19)))
         (conj (atom 20) (imp (atom 21) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (conj (imp (atom 2) bot) (atom 19)) (atom 21))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (imp (atom 18) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (imp (atom 18) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (atom 5)) (imp (atom 5) (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 5) bot),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (conj (imp (atom 18) bot) (atom 19)),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_45 :
    ¬valid
      [(imp (atom 5) bot),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (atom 19),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 10) (atom 3)) (imp (atom 3) (atom 10))),
       (atom 19),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

/- Assumption menu certificates · 5 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (imp (atom 18) bot)]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (conj (imp (atom 2) bot) (atom 19)) (atom 21))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (atom 2)) (imp (atom 2) (atom 21))),
       (conj (imp (atom 18) bot) (atom 19))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 5) bot) (imp (atom 2) bot)),
       (conj (imp (atom 20) (disj (atom 5) (imp (atom 18) bot))) (imp (disj (atom 5) (imp (atom 18) bot))
         (atom 20))),
       (conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (imp (atom 18) bot) (atom 19))]
      (conj (atom 20) (imp (atom 21) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 21) (disj (atom 2) (imp (atom 19) bot))) (imp (disj (atom 2) (imp (atom 19) bot))
         (atom 21))),
       (conj (conj (imp (atom 2) bot) (atom 19)) (atom 21))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))

end Tests.Persistence.Trolley
