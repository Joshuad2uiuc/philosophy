module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · RealDistinction (056)

A reference mind thinks and lacks extension. A and B are distinct possible creations containing
just that mind. The only denial tested is extension. Which worlds God can create is held fixed.

 0  a  mind thinks in A
 1  b  mind thinks in B
 2  c  mind extended in A
 3  d  mind extended in B
 4  e  thought principal in A
 5  f  thought principal in B
 6  g  extension principal in A
 7  h  extension principal in B
-/

namespace Tests.Persistence.RealDistinction

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 43 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_4 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.take_left (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      (conj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 0, 7, 7, 7, 0, 0] rfl

theorem stage_6 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.take_left (.both (.use (.tail _ (.tail _ (.head
    _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))

theorem stage_7 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (conj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.both (.both (.unpack (.head _) (.use (.head _))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))))))) (.both
    (.unpack (.head _) (.use (.tail _ (.head _)))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.head _)) (.use (.head
    _))))))))))))

theorem stage_8 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.take_left (.both (.use (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))
    (.take_right (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.use (.head _)))))))))))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (conj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 0, 0, 7, 7, 0] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.head _)) (.take_left (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.head _)))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [0, 7, 0, 7, 0, 7, 0, 7] rfl

theorem stage_12 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (atom 4),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.take_left
    (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (atom 4),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (conj (atom 1) (imp (atom 3) bot)) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.take_left (.both (.use (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.take_right (.both (.use (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))))))))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 7, 7, 0, 7, 7] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (disj (conj (atom 4) (atom 6)) (conj (atom 5) (atom 7)))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (atom 0) (atom 1)),
       (disj (atom 4) (atom 5)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.take_left (.both (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right (.both
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 4) (atom 5)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 7, 7, 0, 7, 7] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (disj (conj (atom 4) (atom 6)) (conj (atom 5) (atom 7)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _)))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (atom 0) (atom 1)),
       (disj (atom 4) (atom 5)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (atom 4) (atom 5)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.take_left (.both (.use (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (atom 4) (atom 5)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 7, 7, 7, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (atom 4) (atom 5)),
       (imp (atom 2) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6)),
       (conj (atom 0) (atom 1)),
       (conj (atom 4) (atom 5))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.take_left
    (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 4) (atom 5))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  counter [7, 7, 7, 7, 7, 7] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6)),
       (conj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6)),
       (disj (conj (atom 4) (atom 6)) (conj (atom 5) (atom 7)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6)),
       (conj (atom 0) (atom 1)),
       (conj (atom 4) (atom 5))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (disj (atom 4) (atom 5)),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (imp (atom 6) (atom 2)) (imp (atom 7) (atom 3))),
       (atom 4),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0] rfl

/- Assumption menu certificates · 19 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.take_left (.both (.use (.tail _ (.tail _
    (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (disj (conj (atom 4) (atom 6)) (conj (atom 5) (atom 7)))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.take_left (.both (.use (.tail _ (.tail _
    (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (atom 4) (atom 5)),
       (imp (conj (atom 4) (atom 6)) bot),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.take_left
    (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (conj (atom 4) (atom 5)),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.take_left
    (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (disj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.take_left (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (atom 4),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.take_left (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (atom 4),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.take_left (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))))))))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (atom 4),
       (imp (conj (atom 4) (atom 6)) bot),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.take_left (.both (.use (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 4) (atom 0)) (imp (atom 5) (atom 1))),
       (atom 4),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.take_left (.both (.use (.tail _ (.head _))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _))))))))))))

theorem menu_11 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))))))

theorem menu_12 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail
    _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.take_left (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))

theorem menu_13 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 4) (atom 5)),
       (imp (conj (atom 4) (atom 6)) bot),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head _))
    (.take_left (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))))))))

theorem menu_14 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 4) (atom 5)),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))

theorem menu_15 :
    valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 4) (atom 5)),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.tail _ (.head _)) (.head _) (.take_left (.both (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.take_right (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _))))))))))))))

theorem menu_16 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 4),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.take_left (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))

theorem menu_17 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 4),
       (conj (imp (conj (atom 4) (atom 6)) bot) (imp (conj (atom 5) (atom 7)) bot)),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.take_left (.both (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))

theorem menu_18 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 4),
       (imp (conj (atom 4) (atom 6)) bot),
       (imp (atom 2) (atom 6))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.take_left (.both (.use (.tail _ (.tail
    _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))))))

theorem menu_19 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 4),
       (imp (conj (atom 4) (atom 6)) bot),
       (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7)))]
      (disj (conj (atom 0) (imp (atom 2) bot)) (conj (atom 1) (imp (atom 3) bot))) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.take_left
    (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))))))))

end Tests.Persistence.RealDistinction
