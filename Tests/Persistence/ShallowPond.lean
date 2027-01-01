module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ShallowPond (083)

£14 already covers fourteen of fifteen needs including my £5. Another pound is feasible and within
the cumulative allowance. One outsider promises the final unit. A late unit has no rescue value.
Payments occur as scheduled or default entirely. No recovery or discounting.

 0  a  outsider actually pays
 3  d  sixth pound required
 5  f  fair share cap imposed
 6  g  payment guaranteed
 7  h  my extra pound reduces actual unmet need
18  s  scheduled before deadline
19  t  payment arrives in time
-/

namespace Tests.Persistence.ShallowPond

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 44 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot)]
      (imp (atom 3) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot),
       (atom 18)]
      (imp (atom 3) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_3 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot),
       (atom 18),
       (atom 6)]
      (imp (atom 3) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))))))

theorem stage_4 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot),
       (imp (atom 18) bot),
       (atom 6)]
      (imp (atom 3) bot) :=
  counter [7, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot),
       (imp (atom 18) bot),
       (atom 6)]
      (atom 3) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))))) (.step (.tail _ (.head _))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head
    _)))))))))

theorem stage_6 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (atom 6)]
      (imp (atom 3) bot) :=
  counter [7, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (atom 6)]
      (atom 3) :=
  counter [7, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (atom 6),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.use (.head _)))))))

theorem stage_9 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (atom 6),
       (atom 5)]
      (atom 3) :=
  counter [7, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (atom 6),
       (atom 5)]
      (conj (atom 7) (imp (atom 3) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail
    _ (.head _)) (.use (.head _)))))) (.use (.head _))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _))))))))

theorem stage_11 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 6),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _)))))))

theorem stage_12 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 6),
       (atom 5)]
      (conj (atom 7) (imp (atom 3) bot)) :=
  counter [7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_13 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))))))

theorem stage_14 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5)]
      (conj (atom 7) (imp (atom 3) bot)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_15 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot)]
      (conj (atom 7) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (imp (atom 5) bot)]
      (imp (atom 3) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (imp (atom 5) bot)]
      (conj (atom 7) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (imp (atom 5) bot)]
      (imp (atom 7) (atom 3)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))))))))))

theorem stage_19 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (imp (atom 5) bot)]
      (conj (imp (atom 7) (atom 3)) (imp (atom 3) (atom 7))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_20 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3)))]
      (imp (atom 3) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(atom 5)]
      (imp (atom 3) bot) :=
  counter [0, 0, 0, 7, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (conj (conj (atom 6) (imp (atom 18) bot)) (conj (conj (atom 7) (atom 3)) (imp (atom 5) bot)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (conj (conj (atom 6) (atom 18)) (atom 3))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))))))))))

theorem stage_24 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5),
       (atom 3)]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.use (.head _))))))

theorem stage_25 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))))))

theorem stage_26 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3)))]
      (imp (atom 3) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (conj (conj (atom 6) (imp (atom 18) bot)) (conj (conj (atom 7) (atom 3)) (imp (atom 5) bot)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (conj (conj (atom 6) (atom 18)) (atom 3))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))))))

theorem stage_29 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (atom 5),
       (atom 3)]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.use (.head _))))))

theorem stage_30 :
    valid
      [(imp (atom 18) bot),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))))

theorem stage_31 :
    ¬valid
      [(imp (atom 18) bot)]
      (imp (atom 3) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _)))))))

theorem stage_33 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (conj (atom 6) (imp (atom 18) bot)) (conj (conj (atom 7) (atom 3)) (imp (atom 5) bot)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(imp (atom 18) bot),
       (conj (conj (atom 6) (atom 18)) (atom 3))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_35 :
    valid
      [(imp (atom 18) bot),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5),
       (atom 3)]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))

theorem stage_36 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot),
       (atom 18)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot),
       (atom 18),
       (atom 6)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 5) bot),
       (imp (atom 18) bot),
       (atom 6)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (atom 6)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (atom 6),
       (atom 5)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 6),
       (atom 5)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 8 -/

theorem menu_1 :
    valid
      [(imp (atom 5) bot),
       (atom 5)]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem menu_2 :
    valid
      [(conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (imp (atom 18) bot),
       (conj (conj (atom 6) (atom 18)) (atom 3))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem menu_4 :
    valid
      [(conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (atom 5)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _)))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (conj (conj (atom 6) (atom 18)) (atom 3))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 3) (conj (imp (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot))) (imp (conj (imp
         (conj (atom 6) (atom 18)) bot) (imp (atom 5) bot)) (atom 3))),
       (atom 18),
       (atom 6)]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _)))))))))

theorem menu_7 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (conj (conj (atom 6) (atom 18)) (atom 3))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))))))))))

theorem menu_8 :
    valid
      [(imp (atom 6) (atom 0)),
       (conj (imp (atom 19) (conj (atom 0) (atom 18))) (imp (conj (atom 0) (atom 18)) (atom 19))),
       (conj (imp (atom 7) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 7))),
       (conj (imp (atom 3) (conj (atom 7) (imp (atom 5) bot))) (imp (conj (atom 7) (imp (atom 5) bot))
         (atom 3))),
       (atom 18),
       (atom 6)]
      (imp (atom 3) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))))))

end Tests.Persistence.ShallowPond
