module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · UnrealityOfTime (024)

Three ordered dates 0, 1 and 2 each have a clock reading. If neither the 0 indicator nor the 1
indicator lights, the display reads 2. A further bit permits an earlier assessment outside this
sample. No account of passage is encoded.

 0  a  clock at 0 shows 0
 1  b  clock at 0 shows 1
 2  c  clock at 1 shows 0
 3  d  clock at 1 shows 1
 4  e  clock at 2 shows 0
 5  f  clock at 2 shows 1
15  p  an assessment precedes 0
22  w  event 0 was future at some earlier assessment
-/

namespace Tests.Persistence.UnrealityOfTime

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 53 -/

theorem stage_1 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (atom 0) (conj (atom 2) (atom 4)))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (atom 0) (conj (atom 2) (atom 4)))]
      (conj (atom 0) (imp (atom 22) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))

theorem stage_3 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0)]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0)]
      (conj (atom 0) (imp (atom 22) bot)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))

theorem stage_5 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0)]
      (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot))))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot))))]
      (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot)]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot)]
      (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot))]
      (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.both (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _))) (.use (.head _)))
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

theorem stage_13 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) :=
  (.both (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))

theorem stage_14 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) (atom 22)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.both (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.absurd (.head _))) (.use (.head _))) (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))

theorem stage_16 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) (atom 22)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3)),
       (atom 15)]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.both (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.absurd (.head _))) (.use (.head _))) (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))

theorem stage_18 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3)),
       (atom 15)]
      (conj (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot))) (atom 22)) :=
  (.both (.both (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd
    (.head _))) (.use (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))

theorem stage_19 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.head _))) (.both (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _))) (.use (.head _))) (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0)]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (atom 15) bot) (atom 0)) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5)
         bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.head _))) (.both (.cases_on_or (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd
    (.head _))) (.use (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 15) bot) (atom 0)) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5)
         bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.head _))) (.both (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))
    (.use (.head _))) (.use (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22)))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(atom 0),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.head _)) (.both (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _))) (.use (.head _))) (.use (.tail _
    (.tail _ (.head _))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (conj (imp (atom 15) bot) (atom 0)) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5)
         bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 15) bot),
       (conj (atom 0) (conj (atom 2) (atom 4)))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22)))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 15) bot),
       (conj (atom 0) (conj (atom 2) (atom 4)))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (conj (imp (atom 15) bot) (atom 0)) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5)
         bot))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))

theorem stage_42 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 15) bot),
       (conj (atom 0) (conj (atom 2) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 15) bot),
       (atom 0),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.both (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.absurd (.head _))) (.use (.head _))) (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem stage_44 :
    valid
      [(imp (atom 15) bot),
       (atom 0),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.tail _ (.head _))) (.both (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))
    (.use (.head _))) (.use (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem stage_45 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 15) bot),
       (atom 0),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (atom 0) (conj (atom 2) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (imp (atom 15) bot),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (imp (atom 0) bot) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (imp (atom 4)
         bot))) (conj (imp (imp (disj (atom 0) (atom 1)) bot) (imp (disj (atom 2) (atom 3)) bot))
         (imp (imp (disj (atom 2) (atom 3)) bot) (imp (disj (atom 4) (atom 5)) bot)))),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3)),
       (atom 15)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 8 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (conj (atom 2) (atom 4))),
       (conj (imp (atom 4) bot) (imp (atom 5) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use (.head
    _))))))

theorem menu_2 :
    valid
      [(conj (atom 0) (conj (atom 2) (atom 4))),
       (imp (atom 2) bot)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))

theorem menu_3 :
    valid
      [(atom 0),
       (imp (atom 2) bot),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (disj (atom 2) (atom 3))]
      (conj (atom 0) (conj (atom 3) (conj (imp (atom 4) bot) (imp (atom 5) bot)))) :=
  (.both (.use (.head _)) (.both (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _))) (.use (.head _))) (.use (.tail _
    (.tail _ (.head _))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 2) bot),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 4) bot) (imp (atom 5) bot)),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 15) bot) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))

theorem menu_8 :
    valid
      [(imp (atom 15) bot),
       (atom 15)]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

end Tests.Persistence.UnrealityOfTime
