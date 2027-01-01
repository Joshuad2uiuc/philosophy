module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Chariot (046)

Complete assembled endpoints have no common part. Compare a proposed intermediate vehicle
retaining a pole first and an axle second. Transmission means a real causal handoff in the repair
process. Ordinary reports at the endpoints are fixed.

 0  a  first causal handoff
 1  b  second causal handoff
11  l  first record signed
12  m  middle scene occurred
15  p  first proposed token match
16  q  second proposed token match
17  r  second record signed
19  t  certificates independently verified
-/

namespace Tests.Persistence.Chariot

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 43 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1))))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))

theorem stage_6 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 15)) (imp (atom 17) (atom 16)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 15)) (imp (atom 17) (atom 16)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 15)) (imp (atom 17) (atom 16)))),
       (atom 19)]
      (atom 12) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (imp (conj (atom 11) (atom 15)) (atom 0))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (imp (conj (atom 11) (atom 15)) (atom 0))),
       (atom 19)]
      (atom 12) :=
  (.unpack (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))))))))

theorem stage_11 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (imp (conj (atom 11) (atom 15)) (atom 0))),
       (atom 19)]
      (conj (atom 12) (conj (atom 0) (atom 1))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_12 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))))

theorem stage_13 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (atom 19)]
      (conj (atom 12) (conj (atom 0) (atom 1))) :=
  (.both (.unpack (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.use (.head _))))))))))) (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.use (.head _))))))))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use
    (.head _)))))))))))

theorem stage_14 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1))))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1))))]
      (conj (atom 12) (conj (atom 0) (atom 1))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_16 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1))))]
      (imp (atom 19) (conj (atom 12) (conj (atom 0) (atom 1)))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))))))))))) (.both (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))) (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _))))))))))))

theorem stage_17 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (conj (atom 15) (atom 16)),
       (conj (atom 11) (atom 17)),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_18 :
    ¬valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1))))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (conj (atom 11) (atom 17)),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (conj (conj (conj (conj (atom 15) (atom 16)) (atom 12)) (imp (atom 0) bot)) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.two_rules (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem stage_22 :
    ¬valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (conj (atom 15) (atom 16)),
       (conj (atom 11) (atom 17)),
       (atom 19)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_23 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (conj (atom 15) (atom 16)),
       (conj (atom 11) (atom 17)),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))))))))

theorem stage_24 :
    ¬valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1))))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (conj (conj (conj (conj (atom 15) (atom 16)) (atom 12)) (imp (atom 0) bot)) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.two_rules (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem stage_27 :
    ¬valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (conj (atom 15) (atom 16)),
       (conj (atom 11) (atom 17)),
       (atom 19)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_28 :
    valid
      [(atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _)))))))

theorem stage_29 :
    ¬valid
      [(atom 12)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))

theorem stage_31 :
    ¬valid
      [(atom 12),
       (conj (conj (conj (conj (atom 15) (atom 16)) (atom 12)) (imp (atom 0) bot)) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_32 :
    valid
      [(atom 12),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))

theorem stage_33 :
    ¬valid
      [(atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (atom 19)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (atom 19)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 12),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 15)) (imp (atom 17) (atom 16)))),
       (atom 19)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 15)) (imp (atom 17) (atom 16)))),
       (atom 19)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (imp (conj (atom 11) (atom 15)) (atom 0))),
       (atom 19)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (atom 19)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 7, 0, 0] rfl

/- Assumption menu certificates · 12 -/

theorem menu_1 :
    valid
      [(conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))

theorem menu_2 :
    valid
      [(atom 12),
       (conj (atom 11) (atom 17)),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_3 :
    valid
      [(atom 12),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_4 :
    valid
      [(atom 12),
       (atom 19),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_5 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (atom 11) (atom 17)),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.two_rules (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem menu_6 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (atom 11) (atom 0)) (imp (atom 17) (atom 1)))),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.two_rules (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem menu_7 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (atom 19),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.two_rules (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem menu_8 :
    valid
      [(conj (atom 15) (atom 16)),
       (conj (atom 11) (atom 17)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (atom 19)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))) (.unpack
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _))))))))))

theorem menu_9 :
    valid
      [(conj (atom 15) (atom 16)),
       (atom 12),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _))))

theorem menu_10 :
    valid
      [(atom 12),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_11 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (disj (atom 0) (atom 1)) (atom 12)),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _)))))))

theorem menu_12 :
    valid
      [(imp (disj (atom 0) (atom 1)) (atom 12)),
       (imp (atom 19) (conj (imp (conj (atom 11) (atom 15)) (atom 0)) (imp (conj (atom 17) (atom 16))
         (atom 1)))),
       (conj (imp (atom 12) bot) (disj (atom 0) (atom 1)))]
      bot :=
  (.two_rules (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

end Tests.Persistence.Chariot
