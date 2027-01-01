module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SenseCertainty (025)

Two readings report whether it is night. The loose control uses truthful playback. Eligible
origins are one or two prior nights, an optional prior daytime and, in the loose control, the
first consultation itself. A stored explanation must reproduce both truth values from the same
origin.

 0  a  first report says night
 1  b  second report says night
 2  c  first consultation may serve as origin
 3  d  prior daytime eligible
12  m  another prior night eligible
13  n  one prior night eligible
20  u  first prior night fits both reports
21  v  second prior night fits both reports
22  w  some stored origin fits both reports
-/

namespace Tests.Persistence.SenseCertainty

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 2)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))))))))

theorem stage_2 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (imp (atom 3) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (imp (atom 3) bot),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (imp (atom 3) bot),
       (atom 12)]
      (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (imp (atom 22) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.head _))) (.absurd (.head _)))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use
    (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head
    _)))))))))))))

theorem stage_7 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _)) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))))))

theorem stage_8 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (atom 3),
       (atom 12)]
      (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (imp (atom 22) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (atom 3),
       (atom 12)]
      (atom 22) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head
    _)))) (.two_rules (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.use (.head _)))))))))))

theorem stage_10 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _)))))))))))))))))

theorem stage_11 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (atom 12)]
      (atom 22) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _)))))))))))))

theorem stage_12 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (atom 12)]
      (conj (atom 22) (imp (conj (atom 20) (atom 21)) bot)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_13 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 3) bot),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _)))))))))))))))))

theorem stage_14 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 3) bot),
       (atom 12)]
      (conj (atom 22) (imp (conj (atom 20) (atom 21)) bot)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_15 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 3) bot),
       (imp (atom 12) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _)))))))))))))))))

theorem stage_16 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 3) bot),
       (imp (atom 12) bot)]
      (conj (atom 22) (imp (conj (atom 20) (atom 21)) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head
    _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _)))))))))

theorem stage_17 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (imp (atom 12) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (imp (atom 12) bot)]
      (conj (atom 22) (imp (conj (atom 20) (atom 21)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (imp (atom 12) bot)]
      (conj (imp (atom 22) (conj (atom 0) (atom 1))) (imp (conj (atom 0) (atom 1)) (atom 22))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.absurd (.head _)))))) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head
    _)))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.absurd (.head _)))))) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head
    _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _)))))))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 13),
       (atom 2)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head
    _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22)))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(atom 13),
       (atom 2)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (conj (imp (atom 2) bot) (conj (atom 20) (atom 21))) (atom 22))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 0) bot) (imp (atom 1)
         bot))) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.use (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.use (.head _))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 13),
       (atom 2),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22)))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(atom 2)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (conj (imp (atom 2) bot) (conj (atom 20) (atom 21))) (atom 22))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_29 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 0) bot) (imp (atom 1)
         bot))) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.use
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head
    _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.use (.head
    _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))))

theorem stage_30 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 2),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(atom 3),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (imp (atom 0) bot) (imp (atom 1) bot))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail
    _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))))))

theorem stage_32 :
    ¬valid
      [(atom 3)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (imp (atom 0) bot) (imp (atom 1) bot))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(atom 3),
       (conj (conj (imp (atom 2) bot) (conj (atom 20) (atom 21))) (atom 22))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_35 :
    valid
      [(atom 3),
       (conj (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 0) bot) (imp (atom 1)
         bot))) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))

theorem stage_36 :
    ¬valid
      [(atom 3),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (imp (atom 3) bot),
       (atom 12)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (atom 3),
       (atom 12)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (atom 3),
       (atom 12)]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_44 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 3) bot),
       (atom 12)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_45 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 3) bot),
       (imp (atom 12) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (imp (atom 12) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 26 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (atom 3)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))))))

theorem menu_2 :
    valid
      [(atom 3),
       (conj (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 0) bot) (imp (atom 1)
         bot))) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 2)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.use (.head _))))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (atom 0) (atom 1)),
       (conj (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 0) bot) (imp (atom 1)
         bot))) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))

theorem menu_5 :
    ¬valid
      [(conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_6 :
    valid
      [(conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (atom 0) (atom 1)),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _)))))))))))))))))

theorem menu_7 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 0) bot) (imp (atom 1)
         bot))) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))

theorem menu_8 :
    ¬valid
      [(conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_9 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_10 :
    valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (imp (atom 0) bot) (imp (atom 1)
         bot))) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.use (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.use (.head _))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))))))))))))))

theorem menu_11 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_12 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_13 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_14 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_15 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_16 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3),
       (imp (atom 12) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_17 :
    valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (conj (atom 0) (atom 1))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))))))))))))))))

theorem menu_18 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_19 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_20 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3),
       (imp (atom 12) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_21 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_22 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 6, 6, 6] rfl

theorem menu_23 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (atom 3),
       (imp (atom 12) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_24 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

theorem menu_25 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3),
       (atom 12)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 6, 6, 6] rfl

theorem menu_26 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 20) (conj (atom 13) (conj (atom 0) (atom 1)))) (imp (conj (atom 13) (conj (atom
         0) (atom 1))) (atom 20))),
       (conj (imp (atom 21) (conj (atom 12) (conj (atom 0) (atom 1)))) (imp (conj (atom 12) (conj (atom
         0) (atom 1))) (atom 21))),
       (conj (imp (atom 22) (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp (atom 0)
         bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))))))) (imp (disj (disj (atom 20) (atom 21)) (disj (conj (atom 3) (conj (imp
         (atom 0) bot) (imp (atom 1) bot))) (conj (atom 2) (conj (imp (atom 0) (atom 1)) (imp
         (atom 1) (atom 0)))))) (atom 22))),
       (imp (atom 2) bot),
       (atom 3),
       (imp (atom 12) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (atom 22)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 6] rfl

end Tests.Persistence.SenseCertainty
