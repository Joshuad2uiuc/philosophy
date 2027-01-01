module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Lottery (063)

Three possible winners A, B, C. A is distinguished throughout. B and C start in one cell. The
support is the union of cells taken seriously for acceptance. A loss report is licensed only when
expressible and true on that support. No probabilities are inferred.

 0  a  A in support
 1  b  B in support
 2  c  C in support
 9  j  both losses jointly licensed
18  s  B and C distinguished
23  x  loss of A licensed
24  y  loss of B licensed
-/

namespace Tests.Persistence.Lottery

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 44 -/

theorem stage_1 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))

theorem stage_2 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 18) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))) (.use (.tail _
    (.tail _ (.head _)))))

theorem stage_3 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_4 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 18) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_5 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 9) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_6 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 9) bot)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      (conj (atom 23) (imp (atom 9) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      (conj (imp (atom 24) bot) (imp (atom 9) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _))))))))))

theorem stage_11 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2)),
       (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 1) (atom 2)) (imp
         (atom 2) (atom 1))))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2)),
       (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 1) (atom 2)) (imp
         (atom 2) (atom 1))))]
      (conj (imp (atom 24) bot) (imp (atom 9) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))))

theorem stage_13 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2)),
       (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 1) (atom 2)) (imp
         (atom 2) (atom 1))))]
      (conj (conj (imp (atom 23) bot) (imp (atom 24) bot)) (imp (atom 9) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))))

theorem stage_14 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      (conj (conj (imp (atom 23) bot) (imp (atom 24) bot)) (imp (atom 9) bot)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_15 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_16 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 2))]
      (conj (conj (imp (atom 23) bot) (imp (atom 24) bot)) (imp (atom 9) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_17 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 2))]
      (conj (conj (atom 23) (atom 24)) (atom 9)) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.curry_rule (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))))))))))))))

theorem stage_18 :
    valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _)))) (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (conj (atom 18) (atom 2)) (conj (conj (atom 23) (atom 24)) (atom 9)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_22 :
    valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 18) bot) (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _)))))))

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_24 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))))))

theorem stage_25 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_27 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (conj (atom 18) (atom 2)) (conj (conj (atom 23) (atom 24)) (atom 9)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_28 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 18) bot) (atom 24))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _)))))))

theorem stage_29 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (atom 1) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))

theorem stage_31 :
    ¬valid
      [(imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (atom 1) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (atom 1) (atom 2))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_33 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (imp (atom 18) bot),
       (imp (atom 0) bot)]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use
    (.head _))))))))

theorem stage_34 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(imp (atom 18) bot),
       (imp (atom 0) bot)]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (conj (atom 18) (atom 2)) (conj (conj (atom 23) (atom 24)) (atom 9)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_37 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (imp (atom 18) bot) (atom 24))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _)))))))

theorem stage_38 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (imp (atom 18) bot),
       (imp (atom 0) bot)]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_39 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_40 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (atom 1) (atom 2)),
       (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 1) (atom 2)) (imp
         (atom 2) (atom 1))))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 9) (conj (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot)))) (imp (conj
         (atom 18) (conj (imp (atom 0) bot) (imp (atom 1) bot))) (atom 9))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 2))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 11 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 2)),
       (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 1) (atom 2)) (imp
         (atom 2) (atom 1))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(imp (atom 0) bot),
       (conj (atom 1) (atom 2)),
       (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 1) (atom 2)) (imp
         (atom 2) (atom 1))))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _)))))))))

theorem menu_3 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (atom 1) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
    (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (imp (atom 18) bot) (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _)))))))

theorem menu_5 :
    valid
      [(imp (atom 18) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 2))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))))

theorem menu_6 :
    valid
      [(imp (atom 18) bot),
       (imp (atom 0) bot),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 24) (conj (atom 18) (imp (atom 1) bot))) (imp (conj (atom 18) (imp (atom 1) bot))
         (atom 24)))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))))))

theorem menu_7 :
    valid
      [(atom 18),
       (imp (atom 0) bot),
       (conj (imp (atom 18) bot) (atom 24))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_8 :
    valid
      [(atom 18),
       (conj (imp (atom 23) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 23))),
       (conj (imp (atom 18) bot) (atom 24))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_9 :
    valid
      [(atom 18),
       (conj (atom 1) (atom 2)),
       (conj (imp (atom 18) bot) (atom 24))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_10 :
    valid
      [(imp (imp (atom 18) bot) (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))),
       (imp (atom 18) bot),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 2))]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem menu_11 :
    valid
      [(disj (disj (atom 0) (atom 1)) (atom 2)),
       (imp (atom 0) bot),
       (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 1) (atom 2)) (imp
         (atom 2) (atom 1))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head
    _)))))))))

end Tests.Persistence.Lottery
