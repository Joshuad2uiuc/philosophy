module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · MultipleRealizability (073)

Each row assigns alarm or quiet to each score from zero through five. Mammal quiet and alarm score
zero and two. Mollusc quiet and alarm start at one and three, then shift together. A threshold
requires upward closure. No claim identifies an alarm biologically with pain.

 0  a  zero marked alarm
 1  b  one marked alarm
 2  c  two marked alarm
 3  d  three marked alarm
 4  e  four marked alarm
 5  f  five marked alarm
-/

namespace Tests.Persistence.MultipleRealizability

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 48 -/

theorem stage_1 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (imp (atom 1) bot)]
      (conj (atom 3) (atom 5)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (imp (atom 1) bot)]
      (conj (imp (atom 2) bot) (atom 4)) :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_3 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      (conj (atom 3) (atom 5)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      (conj (imp (atom 2) bot) (atom 4)) :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2))]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2))]
      (conj (imp (atom 2) bot) (atom 4)) :=
  counter [0, 0, 7, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 0) bot) (atom 2))]
      (disj (atom 2) (imp (atom 4) bot)) :=
  (.unpack (.head _) (.take_left (.use (.tail _ (.head _)))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2))]
      (conj (imp (atom 3) bot) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5)]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5)]
      (conj (imp (atom 3) bot) (atom 5)) :=
  counter [0, 0, 7, 7, 0, 7] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      (conj (atom 3) (atom 5)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))) (.use (.tail _ (.head _))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      (conj (imp (atom 3) bot) (atom 5)) :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5)))]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_15 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      (conj (imp (atom 3) bot) (atom 5)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _)))))))) (.use (.tail _ (.head _))))

theorem stage_16 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      (disj (conj (imp (atom 2) bot) (atom 4)) (conj (imp (atom 3) bot) (atom 5))) :=
  (.unpack (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      (disj (conj (imp (atom 2) bot) (atom 4)) (conj (imp (atom 3) bot) (atom 5))) :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (imp (atom 1) bot)]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (imp (atom 2) bot) (atom 4))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (imp (atom 0) bot) (atom 2)) (conj (imp (atom 3) bot) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      (conj (atom 3) (atom 5)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot)]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot),
       (conj (imp (atom 2) bot) (atom 4))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot),
       (conj (conj (imp (atom 0) bot) (atom 2)) (conj (imp (atom 3) bot) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      bot :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      bot :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_30 :
    valid
      [(conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot)]
      (conj (atom 3) (atom 5)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))

theorem stage_31 :
    ¬valid
      [(conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (conj (imp (atom 2) bot) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7, 7] rfl

theorem stage_32 :
    valid
      [(conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (conj (conj (imp (atom 0) bot) (atom 2)) (conj (imp (atom 3) bot) (atom 5)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))

theorem stage_33 :
    ¬valid
      [(conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_34 :
    ¬valid
      []
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 2) bot) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (conj (imp (atom 0) bot) (atom 2)) (conj (imp (atom 3) bot) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot),
       (conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot)]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      (conj (atom 3) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot),
       (conj (imp (atom 2) bot) (atom 4))]
      bot :=
  (.unpack (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot),
       (conj (conj (imp (atom 0) bot) (atom 2)) (conj (imp (atom 3) bot) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot),
       (conj (imp (atom 0) bot) (atom 2)),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2))]
      bot :=
  counter [0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5)]
      bot :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      bot :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (atom 5),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5)))]
      (conj (atom 3) (atom 5)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (imp (atom 2) bot) (atom 4))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))

theorem menu_3 :
    valid
      [(conj (imp (atom 0) bot) (atom 2)),
       (conj (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 2))) (conj (imp (atom 2) (atom 3))
         (imp (atom 3) (atom 4)))) (imp (atom 4) (atom 5))),
       (imp (disj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) bot)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))))))

end Tests.Persistence.MultipleRealizability
