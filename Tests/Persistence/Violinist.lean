module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Violinist (039)

Two hosts have endured the same forced connection. One hour suffices to complete rescue. Compare
recovered and exhausted variants. Only continued use is assessed, leaving other ways to harm or
help aside.

 1  b  equally effective immediate backup is available
 2  c  violinist has a directed claim to this hour
 3  d  host must give the hour
 4  e  host is exhausted
 7  h  exhaustion makes continued use seriously costly
12  m  remaining burden counts as modest
15  p  host has made a binding undertaking for this hour
-/

namespace Tests.Persistence.Violinist

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 44 -/

theorem stage_1 :
    valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))

theorem stage_2 :
    ¬valid
      [(imp (atom 12) bot),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 12) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(conj (imp (atom 12) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))) (imp (atom
      2) bot)) :=
  (.both (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))) (imp (atom
      2) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot),
       (imp (atom 7) (atom 4))]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot),
       (imp (atom 7) (atom 4))]
      (conj (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))) (imp (atom
      2) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot),
       (imp (atom 7) (atom 4))]
      (conj (conj (imp (atom 3) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 3))) (imp (atom
      2) bot)) :=
  (.both (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.head _)) (.head
    _) (.use (.head _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 7) (atom 4))]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 7) (atom 4))]
      (conj (conj (imp (atom 3) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 3))) (imp (atom
      2) bot)) :=
  (.both (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.head _)) (.head
    _) (.use (.head _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 7) (atom 4))]
      (conj (conj (imp (atom 3) (conj (imp (atom 7) bot) (imp (atom 1) bot))) (imp (conj (imp
      (atom 7) bot) (imp (atom 1) bot)) (atom 3))) (imp (atom 2) bot)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 7) (atom 4))]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 7) (atom 4))]
      (conj (conj (imp (atom 3) (conj (imp (atom 7) bot) (imp (atom 1) bot))) (imp (conj (imp
      (atom 7) bot) (imp (atom 1) bot)) (atom 3))) (imp (atom 2) bot)) :=
  (.both (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.head _)) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 7) (atom 4))]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 7) (atom 4))]
      (conj (conj (imp (atom 3) (conj (imp (atom 7) bot) (imp (atom 1) bot))) (imp (conj (imp
      (atom 7) bot) (imp (atom 1) bot)) (atom 3))) (imp (atom 2) bot)) :=
  counter [0, 0, 7, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 7) (atom 4))]
      (conj (imp (atom 3) (disj (atom 15) (conj (imp (atom 7) bot) (imp (atom 1) bot)))) (imp
      (disj (atom 15) (conj (imp (atom 7) bot) (imp (atom 1) bot))) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule
    (.head _) (.take_right (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.use (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.take_left (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _)))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail
    _ (.head _)) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _))))))))))))))

theorem stage_18 :
    valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2)))]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (conj (conj (conj (conj (imp (atom 4) bot) (atom 12)) (imp (atom 1) bot)) (imp (atom 15)
         bot)) (atom 3)) (imp (atom 2) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (conj (conj (conj (atom 4) (atom 7)) (imp (atom 15) bot)) (imp (atom 1) bot)) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_24 :
    valid
      [(atom 12),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))

theorem stage_25 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2)))]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (conj (conj (conj (conj (imp (atom 4) bot) (atom 12)) (imp (atom 1) bot)) (imp (atom 15)
         bot)) (atom 3)) (imp (atom 2) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(atom 12),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (conj (conj (conj (atom 4) (atom 7)) (imp (atom 15) bot)) (imp (atom 1) bot)) (atom 2))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))

theorem stage_29 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))

theorem stage_31 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (imp (atom 15) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2)))]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (conj (conj (conj (conj (imp (atom 4) bot) (atom 12)) (imp (atom 1) bot)) (imp (atom 15)
         bot)) (atom 3)) (imp (atom 2) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_36 :
    valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (conj (conj (conj (atom 4) (atom 7)) (imp (atom 15) bot)) (imp (atom 1) bot)) (atom 2))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _))))))))

theorem stage_37 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 12) bot),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 12) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot),
       (imp (atom 7) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 7) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 7) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 12) (imp (conj (atom 4) (atom 7)) bot)) (imp (imp (conj (atom 4) (atom 7)) bot)
         (atom 12))),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 7) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(atom 12),
       (conj (imp (atom 3) (disj (atom 12) (atom 2))) (imp (disj (atom 12) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (conj (conj (conj (conj (atom 4) (atom 7)) (imp (atom 15) bot)) (imp (atom 1) bot)) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))

theorem menu_3 :
    valid
      [(atom 12),
       (conj (imp (atom 3) (disj (conj (atom 12) (imp (atom 1) bot)) (atom 2))) (imp (disj (conj (atom
         12) (imp (atom 1) bot)) (atom 2)) (atom 3))),
       (conj (imp (atom 2) (atom 15)) (imp (atom 15) (atom 2))),
       (imp (atom 15) bot),
       (imp (atom 1) bot)]
      (conj (atom 3) (imp (atom 2) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))

end Tests.Persistence.Violinist
