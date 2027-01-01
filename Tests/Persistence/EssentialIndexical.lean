module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · EssentialIndexical (079)

Each of two worlds has six successful and six failed units. A cue removes blocks of three and one
failed units in each. Success costs 1, failure 7, following 3. Failure always remains. Prior mean
inspection cost is 4.

 0  a  remove three in first world
 1  b  remove one in first
 2  c  remove three in second
 3  d  remove one in second
 8  i  inspect
19  t  break mean ties toward inspection
22  w  use worst loss instead of mean
-/

namespace Tests.Persistence.EssentialIndexical

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 33 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot)]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1))))]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (imp (atom 1) bot)]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (imp (atom 1) bot)]
      (conj (imp (atom 8) (atom 19)) (imp (atom 19) (atom 8))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.absurd (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head
    _)))))))))))))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (imp (atom 1) bot),
       (imp (atom 19) bot)]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (imp (atom 1) bot),
       (imp (atom 19) bot)]
      (conj (imp (atom 8) (atom 19)) (imp (atom 19) (atom 8))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.absurd (.head _))))) (.use (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))))

theorem stage_8 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (atom 1),
       (imp (atom 19) bot)]
      (atom 8) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.use (.head _))))))))))))))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (atom 1),
       (imp (atom 19) bot)]
      (atom 8) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (atom 1),
       (imp (atom 19) bot)]
      (conj (imp (atom 8) (imp (atom 22) bot)) (imp (imp (atom 22) bot) (atom 8))) :=
  (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.use (.head _))))))))))))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1),
       (imp (atom 19) bot)]
      (atom 8) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1),
       (imp (atom 19) bot)]
      (conj (imp (atom 8) (imp (atom 22) bot)) (imp (imp (atom 22) bot) (atom 8))) :=
  (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.two_rules (.head _) (.two_rules (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.use (.head _)))))))))))))))))

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1),
       (imp (atom 19) bot)]
      (atom 8) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1),
       (imp (atom 19) bot)]
      (conj (imp (atom 8) (imp (atom 22) bot)) (imp (imp (atom 22) bot) (atom 8))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1)]
      (atom 8) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.head _)
    (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _)))))))))))))))

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8)))]
      (atom 8) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(atom 0),
       (imp (atom 22) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1)]
      (atom 8) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (conj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (imp (atom 22) bot) (atom 19)) (atom 8)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (conj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (imp (atom 22) bot) (imp (atom 19) bot)) (atom 8)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0)]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (atom 22) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1)]
      (atom 8) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (imp (atom 22) bot) (atom 19)) (atom 8)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (imp (atom 22) bot) (imp (atom 19) bot)) (atom 8)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (imp (atom 1) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (imp (atom 1) bot),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (atom 1),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (atom 1),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1),
       (imp (atom 19) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 1)]
      (atom 8) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.head _)
    (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _)))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (conj (conj (conj (atom 0) (atom 2)) (conj (imp (atom 1) bot) (imp (atom 3) bot))) (conj (conj
         (imp (atom 22) bot) (imp (atom 19) bot)) (atom 8)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 8) (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2)) (disj (disj (atom 1)
         (atom 3)) (atom 19))))) (imp (conj (imp (atom 22) bot) (conj (conj (atom 0) (atom 2))
         (disj (disj (atom 1) (atom 3)) (atom 19)))) (atom 8))),
       (atom 0),
       (imp (atom 22) bot),
       (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3)) (imp
         (atom 3) (atom 1)))),
       (atom 1)]
      (atom 8) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.use (.head _))))))))))))))))))

end Tests.Persistence.EssentialIndexical
