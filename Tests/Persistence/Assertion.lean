module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Assertion (027)

A novice faces the same acceptable hammer weight and limit in framing and finishing. The two
correct reports are supplied. Action means successful application on this one decision, not
mastery.

 0  a  successful framing action
 1  b  successful trim action
 2  c  verified shared technique
 3  d  direct trim skill
 5  f  independent framing repair
13  n  shared nail size
17  r  accurate framing report
18  s  accurate trim report
19  t  independent trim repair
-/

namespace Tests.Persistence.Assertion

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 38 -/

theorem stage_1 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1)))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.use (.head _)))))))))))))))))

theorem stage_2 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1)))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1)))]
      (conj (atom 0) (imp (atom 1) bot)) :=
  counter [7, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1))),
       (imp (atom 19) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1))),
       (imp (atom 19) bot)]
      (conj (atom 0) (imp (atom 1) bot)) :=
  counter [7, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_7 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot)]
      (conj (atom 0) (imp (atom 1) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _
    (.head _)) (.use (.head _)))))))))

theorem stage_8 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot)]
      (conj (atom 18) (imp (atom 1) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.tail _ (.head _)) (.use (.head _)))))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot)]
      (conj (atom 18) (imp (atom 1) bot)) :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 13)]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0] rfl

theorem stage_12 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 13)]
      (conj (atom 18) (imp (atom 1) bot)) :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0] rfl

theorem stage_13 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 13),
       (imp (atom 13) (atom 2))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.head _))))))))))))))))))))

theorem stage_14 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 13),
       (imp (atom 13) (atom 2))]
      (conj (atom 18) (imp (atom 1) bot)) :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0] rfl

theorem stage_15 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 2)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))))))))))))))))))

theorem stage_16 :
    valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1))),
       (conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0)))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.two_rules (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0)))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1))),
       (conj (atom 13) (conj (atom 0) (conj (atom 18) (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1))),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1))),
       (conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0)))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_22 :
    valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1))),
       (conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (imp (atom 13) (atom 2))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.two_rules (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))))))))

theorem stage_23 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (imp (atom 13) (atom 2))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1))),
       (conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (imp (atom 13) (atom 2))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (conj (atom 5) (conj (atom 17) (atom 18))),
       (atom 2)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.head _)) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.tail _
    (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.use (.head _)))))))))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (atom 2)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (conj (atom 13) (conj (atom 0) (conj (atom 18) (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (conj (atom 5) (conj (atom 17) (atom 18))),
       (atom 2)]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1)))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1))),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (atom 19)))) (imp (disj (atom 3) (conj (atom
         18) (atom 19))) (atom 1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 13)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 13),
       (imp (atom 13) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (imp (atom 19) bot),
       (imp (atom 3) bot),
       (atom 2)]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

/- Assumption menu certificates · 10 -/

theorem menu_1 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1)))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.use (.head _)))))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 5) (atom 19))))) (imp (disj (atom
         3) (conj (atom 18) (disj (atom 5) (atom 19)))) (atom 1))),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (imp (atom 3) bot),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_4 :
    valid
      [(conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (imp (atom 3) bot),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_5 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (atom 13),
       (imp (atom 13) (atom 2))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem menu_7 :
    valid
      [(conj (atom 5) (conj (atom 17) (atom 18))),
       (conj (imp (atom 0) (conj (atom 5) (atom 17))) (imp (conj (atom 5) (atom 17)) (atom 0))),
       (conj (imp (atom 1) (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))))
         (imp (disj (atom 3) (conj (atom 18) (disj (atom 19) (conj (atom 2) (atom 5))))) (atom
         1))),
       (atom 2)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))))))))

theorem menu_8 :
    valid
      [(imp (atom 3) bot),
       (atom 13),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))

theorem menu_9 :
    valid
      [(imp (atom 3) bot),
       (imp (atom 13) (atom 2)),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))

theorem menu_10 :
    valid
      [(imp (atom 3) bot),
       (atom 2),
       (conj (atom 3) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))

end Tests.Persistence.Assertion
