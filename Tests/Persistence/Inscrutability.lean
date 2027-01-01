module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Inscrutability (029)

Ear and tail have one owner. Each row completes a free additional binary predicate, distinct from
equality, on four ordered pairs. A grouping is possible when some completion is constant on all
four. The old manual is held fixed.

 0  a  ear–ear answer
 1  b  ear–tail answer
 2  c  tail–ear answer
 3  d  tail–tail answer
23  x  ear–tail was recorded
24  y  tail–ear was recorded
-/

namespace Tests.Persistence.Inscrutability

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot)))]
      (imp (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))))
      bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (imp (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))))
      bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_6 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (imp (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))))
      bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.use (.head _))))))))))))))))

theorem stage_7 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_8 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot)))]
      (imp (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))))
      bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot)))]
      (imp (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))))
      bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_12 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot)))]
      (imp (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))))
      bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head
    _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_13 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.use (.head _))))) (.both (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.use (.head _))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.use (.head _)))))))

theorem stage_14 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      (imp (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))))
      bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_15 :
    ¬valid
      [(atom 0),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_16 :
    ¬valid
      [(conj (atom 0) (atom 3))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7] rfl

theorem stage_17 :
    ¬valid
      [(conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_18 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 0) (conj (atom 3) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (conj (atom 1)
         (atom 2))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 0) (conj (atom 3) (conj (atom 23) (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_21 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.use (.head _))))) (.both (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.use (.head _))))) (.both (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.head _)) (.use (.head _)))))))

theorem stage_22 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7] rfl

theorem stage_23 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1))),
       (conj (atom 0) (conj (atom 3) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (conj (atom 1)
         (atom 2))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1))),
       (conj (atom 0) (conj (atom 3) (conj (atom 23) (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_26 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.use (.head _))))) (.both (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.use (.head _))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.head _)) (.head _) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.use
    (.head _)))))))

theorem stage_27 :
    ¬valid
      []
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 0) (conj (atom 3) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (conj (atom 1)
         (atom 2))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (atom 0) (conj (atom 3) (conj (atom 23) (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (atom 0) (conj (atom 3) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (conj (atom 1)
         (atom 2))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (atom 0) (conj (atom 3) (conj (atom 23) (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2))),
       (conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.use (.tail _ (.head _)))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _))))) (.both (.both
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _))))) (.both (.intro_imp (.unpack (.tail
    _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.use (.head _)))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2))),
       (conj (atom 0) (conj (atom 3) (conj (imp (atom 23) bot) (conj (imp (atom 24) bot) (conj (atom 1)
         (atom 2))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    valid
      [(conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2))),
       (conj (atom 0) (conj (atom 3) (conj (atom 23) (imp (atom 1) bot))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2))),
       (conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (imp (atom 1) bot)) (imp (atom 24) (imp (atom 2) bot)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_49 :
    ¬valid
      [(atom 0),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _)))))))))

theorem menu_2 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (imp (atom 2) bot))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.use (.head _))))) (.both (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.use (.head _))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.head _)) (.head _) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.use
    (.head _)))))))

theorem menu_3 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (imp (atom 24) bot)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2))),
       (conj (imp (atom 1) (atom 2)) (imp (atom 2) (atom 1)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.use (.head _))))) (.both (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.use (.head _))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.head _)) (.head _) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.use
    (.head _)))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 23) (atom 1)) (imp (atom 24) (atom 2)))]
      (conj (conj (imp (atom 0) (atom 3)) (imp (atom 3) (atom 0))) (conj (conj (imp (atom 0) (atom
      1)) (imp (atom 1) (atom 0))) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.use (.head _))))) (.both (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.use (.head _))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.use (.head _)))))))

end Tests.Persistence.Inscrutability
