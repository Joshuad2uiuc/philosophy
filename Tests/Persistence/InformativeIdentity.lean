module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · InformativeIdentity (032)

Three conditional presentations refer to the same Venus proposition. Acceptance records truth
across the prior, even for an unfamiliar form. The direct report ranges only over these three
guises.

 0  a  morning-to-evening accepted
 1  b  evening-to-morning accepted
 3  d  direct report succeeds
 5  f  reflexive form familiar
12  m  morning-to-evening familiar
13  n  evening-to-morning familiar
17  r  morning-to-morning accepted
-/

namespace Tests.Persistence.InformativeIdentity

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 42 -/

theorem stage_1 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (imp (atom 13) bot),
       (conj (imp (atom 3) (disj (atom 17) (disj (atom 0) (atom 1)))) (imp (disj (atom 17) (disj (atom 0)
         (atom 1))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))

theorem stage_2 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (imp (atom 13) bot)),
       (conj (imp (atom 3) (disj (atom 17) (disj (atom 0) (atom 1)))) (imp (disj (atom 17) (disj (atom 0)
         (atom 1))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))

theorem stage_3 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (imp (atom 13) bot)),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _))))))))))))

theorem stage_5 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.use
    (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))))))))))

theorem stage_7 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _
    (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))))

theorem stage_8 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (imp (atom 3) bot) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (conj (atom 3) (imp (atom 1) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))

theorem stage_10 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (conj (atom 3) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))))))))))))

theorem stage_13 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (imp (atom 3) bot) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_15 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (conj (imp (atom 3) (atom 13)) (imp (atom 13) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.absurd
    (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use
    (.tail _ (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head
    _))))))))))))

theorem stage_16 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (conj (imp (atom 3) (atom 13)) (imp (atom 13) (atom 3))) :=
  counter [0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_18 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (conj (imp (atom 3) (disj (atom 13) (atom 5))) (imp (disj (atom 13) (atom 5)) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.take_right (.use (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.take_left (.use (.tail _
    (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))))

theorem stage_19 :
    valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (atom 12)]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (atom 12)]
      (atom 3) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 3) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13)))) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 3) (conj (atom 12) (imp (atom 0) bot)))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (atom 12)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_25 :
    valid
      [(atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 17) (conj (atom 0) (imp (atom 1) bot)))]
      (atom 3) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.use (.head _))))))))))

theorem stage_26 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot)))]
      (atom 3) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    valid
      [(atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 3) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13)))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))

theorem stage_29 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 3) (conj (atom 12) (imp (atom 0) bot)))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 17) (conj (atom 0) (imp (atom 1) bot)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem stage_32 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot)))]
      (atom 3) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (imp (atom 13) bot),
       (conj (imp (atom 3) (disj (atom 17) (disj (atom 0) (atom 1)))) (imp (disj (atom 17) (disj (atom 0)
         (atom 1))) (atom 3)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (imp (atom 13) bot)),
       (conj (imp (atom 3) (disj (atom 17) (disj (atom 0) (atom 1)))) (imp (disj (atom 17) (disj (atom 0)
         (atom 1))) (atom 3)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (imp (atom 13) bot)),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 16 -/

theorem menu_1 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 3) (disj (atom 17) (disj (atom 0) (atom 1)))) (imp (disj (atom 17) (disj (atom 0)
         (atom 1))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))

theorem menu_2 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _))))))))))))

theorem menu_3 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.head _))
    (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.use (.head _)))))))))))

theorem menu_4 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (atom 12),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.head _)) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _))))))))))

theorem menu_5 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 3) (disj (atom 17) (disj (atom 0) (atom 1)))) (imp (disj (atom 17) (disj (atom 0)
         (atom 1))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))

theorem menu_6 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.head _)
    (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.head _) (.two_rules (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))))))))))

theorem menu_7 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _
    (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3))),
       (conj (atom 3) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13)))) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))

theorem menu_9 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.head _) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _)))))))))))))

theorem menu_10 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _)))))))))))

theorem menu_11 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (atom 12),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.head _) (.two_rules (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _))))))))))))

theorem menu_12 :
    valid
      [(conj (atom 17) (conj (atom 0) (imp (atom 1) bot))),
       (atom 12),
       (conj (imp (atom 3) (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj (atom 1)
         (atom 13))))) (imp (disj (conj (atom 17) (atom 5)) (disj (conj (atom 0) (atom 12)) (conj
         (atom 1) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use
    (.head _))))))))))

theorem menu_13 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 3) (disj (atom 17) (disj (atom 0) (atom 1)))) (imp (disj (atom 17) (disj (atom 0)
         (atom 1))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))

theorem menu_14 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (conj (atom 12) (imp (atom 13) bot))),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.head _)
    (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.head _) (.two_rules (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))))))))))

theorem menu_15 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (conj (imp (atom 5) bot) (atom 12)),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.head _) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.head _) (.two_rules (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _)))))))))))))

theorem menu_16 :
    valid
      [(conj (atom 17) (conj (imp (atom 0) bot) (atom 1))),
       (atom 12),
       (conj (imp (atom 3) (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj (atom 12)
         (atom 13))))) (imp (conj (disj (atom 17) (disj (atom 0) (atom 1))) (disj (atom 5) (disj
         (atom 12) (atom 13)))) (atom 3)))]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.head _) (.two_rules
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.use (.head _))))))))))))

end Tests.Persistence.InformativeIdentity
