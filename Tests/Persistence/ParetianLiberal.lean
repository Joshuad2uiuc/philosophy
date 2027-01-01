module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ParetianLiberal (093)

Defection earns one and the other's cooperation earns two. DD is always available and a pure
equilibrium under feasible unilateral moves. Compare the full game with deletion of CC or DC or
both. CD stays. Test only two specified social powers.

 0  a  mutual cooperation CC is feasible
 2  c  the three specified comparisons close a cycle
 4  e  DD is Pareto efficient on the menu
 5  f  first move DC over CC has social authority
15  p  unanimity is enforced
18  s  second move DD over DC has social authority
20  u  both retain free choice of either bit against each of the other's actions
23  x  first alone defects DC is feasible
-/

namespace Tests.Persistence.ParetianLiberal

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 39 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_3 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      (atom 2) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head
    _)))))))))))))))

theorem stage_4 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      (imp (atom 4) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18)]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18)]
      (imp (imp (atom 2) bot) (atom 4)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18),
       (atom 23)]
      (atom 2) :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18),
       (atom 23)]
      (imp (imp (atom 2) bot) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.use (.head _)))))))))))))))) (.use (.head _)))))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18),
       (atom 23)]
      (imp (atom 4) (atom 20)) :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18),
       (atom 23)]
      (atom 2) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18),
       (atom 23)]
      (imp (atom 4) (atom 20)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18),
       (atom 23)]
      (imp (imp (atom 2) bot) (atom 4)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18)]
      (imp (imp (atom 2) bot) (atom 4)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18)]
      (imp (atom 20) (imp (atom 4) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 18)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 18)]
      (imp (atom 20) (imp (atom 4) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _))))))))))

theorem stage_19 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 18)]
      (imp (conj (atom 20) (imp (atom 2) bot)) (imp (atom 4) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      (atom 2) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head
    _)))))))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2)))]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (conj (conj (atom 20) (imp (atom 4) bot)) (conj (imp (atom 2) bot) (atom 15)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (conj (conj (atom 20) (atom 15)) (conj (atom 5) (conj (atom 18) (imp (atom 2) bot))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use
    (.head _))))))))))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      bot :=
  counter [7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2)))]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (conj (conj (atom 20) (imp (atom 4) bot)) (conj (imp (atom 2) bot) (atom 15)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (conj (conj (atom 20) (atom 15)) (conj (atom 5) (conj (atom 18) (imp (atom 2) bot))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.use (.head _))))))))))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      bot :=
  counter [7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      (atom 2) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.use (.head _)))))))))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      bot :=
  counter [7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 5),
       (atom 18),
       (atom 23)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18),
       (atom 23)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 4) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 4))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 2 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (atom 15),
       (atom 20),
       (atom 5),
       (atom 18)]
      (atom 2) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.use (.head _)))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 20) (conj (atom 0) (atom 23))) (imp (conj (atom 0) (atom 23)) (atom 20))),
       (conj (imp (atom 2) (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))))
         (imp (conj (atom 0) (conj (atom 23) (conj (atom 5) (conj (atom 18) (atom 15))))) (atom
         2))),
       (conj (conj (atom 20) (atom 15)) (conj (atom 5) (conj (atom 18) (imp (atom 2) bot))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use
    (.head _))))))))))))))))))))

end Tests.Persistence.ParetianLiberal
