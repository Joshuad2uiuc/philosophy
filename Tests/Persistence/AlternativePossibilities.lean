module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · AlternativePossibilities (037)

Joe actually declines and is blamed. Two voluntary recognized alternatives are taking coffee or
calling an adviser. Relief refers to this circumstance. The evidence test is a proposed additional
requirement.

 0  a  call would relieve blame
 2  c  coffee would relieve blame
 4  e  adequate grounds for coffee expectation
 7  h  adequate grounds for call expectation
15  p  Joe expects coffee relief
16  q  Joe expects relief by calling
17  r  some alternative passes
19  t  test of coffee dose supports relief
21  v  test is valid for this cup
-/

namespace Tests.Persistence.AlternativePossibilities

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _))))))))

theorem stage_2 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17)))]
      (atom 17) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_3 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.two_rules (.head _) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _))))))))))))

theorem stage_4 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_5 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_6 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))))))

theorem stage_7 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (imp (atom 17) bot) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_8 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (conj (atom 17) (imp (atom 4) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (conj (atom 17) (imp (atom 4) bot)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4)))]
      (atom 17) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4)))]
      (conj (atom 17) (imp (atom 4) bot)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19)]
      (atom 17) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_14 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))

theorem stage_15 :
    ¬valid
      [(atom 15),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      (atom 17) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_16 :
    valid
      [(atom 15),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.head _) (.use (.head _))))
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.absurd (.head
    _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))))

theorem stage_17 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))

theorem stage_18 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16))]
      (atom 17) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (conj (atom 2) (atom 15)) (conj (imp (atom 4) bot) (imp (atom 17) bot)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_21 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))))

theorem stage_22 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_23 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17))),
       (atom 21)]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17))),
       (atom 21)]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17))),
       (atom 21)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 7] rfl

theorem stage_26 :
    valid
      [(conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _))))))))

theorem stage_27 :
    ¬valid
      [(conj (atom 0) (atom 16))]
      (atom 17) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 0) (atom 16)),
       (conj (conj (atom 2) (atom 15)) (conj (imp (atom 4) bot) (imp (atom 17) bot)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_29 :
    valid
      [(conj (atom 0) (atom 16)),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _)))))))

theorem stage_30 :
    ¬valid
      [(conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17)))]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (conj (atom 2) (atom 15)) (conj (imp (atom 4) bot) (imp (atom 17) bot)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_35 :
    valid
      [(conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _)))))))))))))

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 4) bot) (atom 7))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 0) bot) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 15),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

/- Assumption menu certificates · 16 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(conj (atom 0) (atom 16)),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))))))))))))

theorem menu_5 :
    valid
      [(conj (atom 0) (atom 16)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _)))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _)))))))))))))

theorem menu_7 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 17) (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))) (imp (disj (conj
         (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (atom 17)))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.use (.head _))))))))

theorem menu_8 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17))),
       (conj (imp (atom 4) bot) (atom 7))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.two_rules (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))))))))

theorem menu_9 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))))))))))))

theorem menu_10 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (imp (atom 17) (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom 0) (atom
         16)) (atom 7)))) (imp (disj (conj (conj (atom 2) (atom 15)) (atom 4)) (conj (conj (atom
         0) (atom 16)) (atom 7))) (atom 17))),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (atom 19),
       (atom 21)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))))))))

theorem menu_11 :
    valid
      [(conj (atom 2) (atom 15)),
       (conj (atom 0) (imp (atom 16) bot)),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))))

theorem menu_12 :
    valid
      [(conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 17) (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16))) (disj (atom
         4) (atom 7)))) (imp (conj (disj (conj (atom 2) (atom 15)) (conj (atom 0) (atom 16)))
         (disj (atom 4) (atom 7))) (atom 17))),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _)))))))

theorem menu_13 :
    valid
      [(conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 4) bot) (atom 7)),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _)))))))

theorem menu_14 :
    valid
      [(conj (atom 0) (imp (atom 16) bot)),
       (conj (imp (atom 4) (conj (atom 19) (atom 21))) (imp (conj (atom 19) (atom 21)) (atom 4))),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _)))))))

theorem menu_15 :
    valid
      [(conj (atom 0) (imp (atom 16) bot)),
       (atom 19),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _)))))))

theorem menu_16 :
    valid
      [(conj (atom 0) (imp (atom 16) bot)),
       (atom 21),
       (conj (conj (atom 2) (conj (atom 15) (imp (atom 4) bot))) (conj (conj (imp (atom 0) bot) (atom 7))
         (atom 17)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _)))))))

end Tests.Persistence.AlternativePossibilities
