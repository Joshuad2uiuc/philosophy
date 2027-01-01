module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SleepingBeauty (070)

Sunday stake 15 returns 30 on Tails. Each paid waking purchase costs 10 and returns 20 on Heads.
Monday's purchase decision is the same on either coin outcome. Tuesday exists only on Tails. No
probabilities are assigned to waking.

 3  d  second purchase charged separately
 5  f  each waking offer accepted in isolation
 7  h  net loss on Heads
11  l  net loss on Tails
12  m  Monday ticket purchased
15  p  package approved in advance
18  s  Sunday stake placed
19  t  Tuesday ticket purchased if offered
21  v  package veto available
-/

namespace Tests.Persistence.SleepingBeauty

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 37 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3)]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (atom 12))]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_3 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19)))]
      (conj (atom 7) (atom 11)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.use (.head _)))))))))))))))))

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19)))]
      (conj (conj (atom 7) (atom 11)) (atom 15)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (atom 7) (atom 11)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.use (.head _)))))))))))))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (conj (atom 7) (atom 11)) (atom 15)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot)),
       (atom 21)]
      (conj (atom 7) (atom 11)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.use (.head _)))))))))))))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot)),
       (atom 21)]
      (conj (conj (atom 7) (atom 11)) (atom 15)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot)),
       (atom 21)]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot)),
       (atom 21)]
      (conj (atom 7) (imp (atom 11) bot)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.use (.head _)))))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _)))))))))))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (atom 7) (imp (atom 11) bot)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (atom 7) (imp (atom 11) bot)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.tail _ (.head _)) (.use (.head _))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (imp (atom 7) bot) (imp (atom 11) bot)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (conj (imp (atom 7) bot) (imp (atom 11) bot)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_18 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      (imp (conj (atom 7) (atom 11)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.tail _ (.head _)) (.use (.head _))))) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11)))]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19)))]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (conj (conj (conj (atom 18) (atom 5)) (imp (atom 15) bot)) (conj (atom 12) (atom 19)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_22 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (conj (imp (atom 3) bot) (conj (atom 7) (atom 11)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _))
    (.use (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _)))))))))))

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19)))]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (atom 18),
       (atom 5),
       (atom 3)]
      (conj (atom 7) (atom 11)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.use (.head
    _)))))))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (imp (atom 5) (conj (atom 12) (atom 19)))]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(atom 18),
       (atom 5),
       (atom 3)]
      (conj (atom 7) (atom 11)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (conj (conj (conj (atom 18) (atom 5)) (imp (atom 15) bot)) (conj (atom 12) (atom 19)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_28 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (conj (imp (atom 3) bot) (conj (atom 7) (atom 11)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.use (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (atom 18),
       (atom 5),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (atom 12))]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot)),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 5),
       (imp (atom 3) bot),
       (conj (imp (conj (atom 12) (atom 19)) (conj (atom 5) (disj (imp (atom 21) bot) (atom 15)))) (imp
         (conj (atom 5) (disj (imp (atom 21) bot) (atom 15))) (conj (atom 12) (atom 19)))),
       (imp (conj (conj (atom 21) (atom 3)) (atom 18)) (imp (atom 15) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (atom 5),
       (atom 3),
       (imp (atom 5) (conj (atom 12) (atom 19)))]
      (conj (atom 7) (atom 11)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.use (.head _)))))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 7) (atom 18)) (imp (atom 18) (atom 7))),
       (conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (conj (imp (atom 3) bot) (conj (atom 7) (atom 11)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _))
    (.use (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _)))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 11) (disj (conj (atom 18) (conj (conj (atom 12) (atom 19)) (atom 3))) (conj (imp
         (atom 18) bot) (disj (atom 12) (atom 19))))) (imp (disj (conj (atom 18) (conj (conj (atom
         12) (atom 19)) (atom 3))) (conj (imp (atom 18) bot) (disj (atom 12) (atom 19)))) (atom
         11))),
       (atom 18),
       (conj (imp (atom 3) bot) (conj (atom 7) (atom 11)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.use (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use
    (.head _)))))))))

theorem menu_4 :
    valid
      [(atom 3),
       (conj (imp (atom 3) bot) (conj (atom 7) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))

end Tests.Persistence.SleepingBeauty
