module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Utility (085)

Compare (2,0) to (0,1). Each private multiplier is one or three, preserving both private orders.
Sum the scaled amounts. A possible final squaring of the total leaves the same strict comparisons.
No empirical calibration.

 0  a  first allocation strictly wins
 1  b  second allocation strictly wins
 4  e  one reported unit for either recipient gives equal social value at zero
18  s  square the aggregate after summing
23  x  first multiplier is three
24  y  second multiplier is three
25  z  first recipient’s next score increment grows between zero and one unit
-/

namespace Tests.Persistence.Utility

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 118 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4)))]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (atom 24)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (atom 24)]
      (atom 1) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (atom 24),
       (imp (atom 23) bot)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_6 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (atom 24),
       (imp (atom 23) bot)]
      (atom 1) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.use (.head _))))))

theorem stage_7 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (atom 24),
       (imp (atom 23) bot)]
      (conj (atom 1) (imp (atom 4) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _)))))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (imp (atom 23) bot)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (imp (atom 23) bot)]
      (conj (atom 1) (imp (atom 4) bot)) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (imp (atom 23) bot)]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.absurd (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.absurd (.head _)))) (.nested
    (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _)))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18)]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem stage_13 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))

theorem stage_14 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_15 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _)))))))))))))

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem stage_17 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 2, 2, 7] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (atom 0) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))

theorem stage_22 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))

theorem stage_23 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))) (.use (.head
    _))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 2, 2, 7] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (conj (imp (atom 0) (atom 4)) (imp (atom 4) (atom 0))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.cases_on_or
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))))))))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (atom 0) (atom 4)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))) (.use (.head _))))))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head
    _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _))))))))

theorem stage_30 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))) (.use (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_31 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (conj (atom 0) (atom 4)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))) (.use (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (conj (atom 0) (atom 4)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 2, 2, 7] rfl

theorem stage_35 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (conj (atom 0) (atom 4)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))))))))))

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))

theorem stage_38 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _
    (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))) (.use (.head _)))))))))))))

theorem stage_39 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _)))))))))))))

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_41 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0] rfl

theorem stage_43 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (atom 0) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (atom 0) (atom 4)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_45 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _)))))) (.use (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_46 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _
    (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))) (.use (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_47 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))))))

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (conj (atom 0) (atom 4)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_49 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (conj (atom 0) (atom 4)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _))))) (.use (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (conj (atom 0) (atom 4)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0] rfl

theorem stage_51 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (conj (atom 0) (atom 4)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))))))))))

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot)]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_54 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 0) (imp (atom 0) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))

theorem stage_55 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 23) (imp (atom 23) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step
    (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_56 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 24) (imp (atom 24) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _)))))))))))))

theorem stage_57 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_58 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_59 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0] rfl

theorem stage_60 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot)]
      (imp (imp (atom 0) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_61 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot)]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_62 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 0) (imp (atom 0) bot))]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))) (.use (.head _))))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))

theorem stage_63 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 23) (imp (atom 23) bot))]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step
    (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))) (.use (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _)))))))

theorem stage_64 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))

theorem stage_65 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_66 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))) (.use (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _)))))))

theorem stage_67 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0] rfl

theorem stage_68 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot)]
      (imp (imp (conj (conj (atom 0) (atom 4)) (imp (atom 25) bot)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail
    _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.use (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))) (.use (.head
    _)))))))))))))))))))))

theorem stage_69 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_70 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.use (.head
    _)))))))))))))

theorem stage_71 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_72 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_73 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_74 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_75 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0] rfl

theorem stage_76 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (atom 0) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head
    _))))))))))))))

theorem stage_77 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_78 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_79 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) bot) (atom 24)) (conj (atom 1) (imp (atom 4) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_80 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (imp (atom 4) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.use (.head _))))))

theorem stage_81 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_82 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_83 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))) (.use (.head _)))))))))))))

theorem stage_84 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head
    _)))))))))))))

theorem stage_85 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_86 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 25) (imp (atom 25) bot))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem stage_87 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (atom 0) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))) (.use (.head
    _))))))))))))

theorem stage_88 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24)),
       (imp (imp (imp (atom 25) bot) bot) (atom 25))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0] rfl

theorem stage_89 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (atom 0) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _)
    (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_90 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_91 :
    ¬valid
      [(conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_92 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) bot) (atom 24)) (conj (atom 1) (imp (atom 4) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_93 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (imp (atom 4) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _))))))

theorem stage_94 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_95 :
    ¬valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_96 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))

theorem stage_97 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 23) (imp (atom 23) bot))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_98 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 24) (imp (atom 24) bot))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _)))))))))))))

theorem stage_99 :
    ¬valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 4) (imp (atom 4) bot))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_100 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_101 :
    ¬valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2] rfl

theorem stage_102 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (atom 0) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head
    _))))))))))))))

theorem stage_103 :
    ¬valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_104 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_105 :
    ¬valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) bot) (atom 24)) (conj (atom 1) (imp (atom 4) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_106 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (imp (atom 4) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))

theorem stage_107 :
    ¬valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_108 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_109 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) bot) (atom 24)) (conj (atom 1) (imp (atom 4) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_110 :
    valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (imp (atom 4) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))

theorem stage_111 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_112 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_113 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_114 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (atom 24)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_115 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (atom 24),
       (imp (atom 23) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_116 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (imp (atom 23) bot)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_117 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_118 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 30 -/

theorem menu_1 :
    valid
      [(atom 24),
       (imp (atom 23) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))

theorem menu_2 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_3 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (imp (atom 23) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.use (.head _))))) (.use (.head _))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (atom 24),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head
    _)) (.head _) (.use (.head _)))))))

theorem menu_5 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6] rfl

theorem menu_6 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_7 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_8 :
    valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (imp (atom 4) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.use (.head _))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (imp (atom 23) bot),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (imp (atom 4) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 24),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (imp (atom 4) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))

theorem menu_11 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6] rfl

theorem menu_12 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_13 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_14 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6] rfl

theorem menu_15 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_16 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_17 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6] rfl

theorem menu_18 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem menu_19 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem menu_20 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem menu_21 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem menu_22 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem menu_23 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem menu_24 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem menu_25 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem menu_26 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem menu_27 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem menu_28 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

theorem menu_29 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (atom 18),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 7] rfl

theorem menu_30 :
    ¬valid
      [(conj (imp (atom 25) (atom 18)) (imp (atom 18) (atom 25))),
       (conj (imp (atom 0) (disj (atom 23) (imp (atom 24) bot))) (imp (disj (atom 23) (imp (atom 24)
         bot)) (atom 0))),
       (conj (imp (atom 1) (conj (imp (atom 23) bot) (atom 24))) (imp (conj (imp (atom 23) bot) (atom
         24)) (atom 1))),
       (conj (imp (atom 4) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 4))),
       (imp (atom 18) bot),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (atom 0) :=
  counter [6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0] rfl

end Tests.Persistence.Utility
