module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · PrivateLanguage (018)

Compare day two with an anchor day. The reviewer initially sees a positive mark, a felt match and
a pressure rise. Classifier behavior is varied while the book stays fixed.

 0  a  apparent match
 2  c  classifier reports match
12  m  second mark
15  p  pressure rises
18  s  episode recurs by an assumed separate standard
19  t  classifier trained from external labels
21  v  classifier passes held-out trials
-/

namespace Tests.Persistence.PrivateLanguage

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 52 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (conj (imp (atom 2) (atom 12)) (imp (atom 12) (atom 2)))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (conj (imp (atom 2) (atom 12)) (imp (atom 12) (atom 2))),
       (atom 19)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (conj (imp (atom 2) (atom 12)) (imp (atom 12) (atom 2))),
       (atom 19),
       (atom 21)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_5 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21)]
      (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_6 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21),
       (atom 2)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_7 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21),
       (atom 2)]
      (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21),
       (atom 2)]
      (conj (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) (conj (imp (atom 12) (atom
      18)) (imp (atom 18) (atom 12)))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (atom 19),
       (atom 21),
       (atom 2)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_10 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (atom 19),
       (atom 21),
       (atom 2)]
      (conj (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) (conj (imp (atom 12) (atom
      18)) (imp (atom 18) (atom 12)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.both (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_11 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (atom 19),
       (atom 21),
       (imp (atom 2) bot)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (atom 19),
       (atom 21),
       (imp (atom 2) bot)]
      (conj (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) (conj (imp (atom 12) (atom
      18)) (imp (atom 18) (atom 12)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (atom 19),
       (atom 21),
       (imp (atom 2) bot)]
      (conj (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) (imp (conj (imp (atom 12)
      (atom 18)) (imp (atom 18) (atom 12))) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7, 7, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21),
       (imp (atom 2) bot)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_15 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21),
       (imp (atom 2) bot)]
      (conj (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) (imp (conj (imp (atom 12)
      (atom 18)) (imp (atom 18) (atom 12))) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _)))))))))))

theorem stage_16 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (imp (atom 2) bot)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_17 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (imp (atom 2) bot)]
      (conj (conj (imp (atom 12) (atom 15)) (imp (atom 15) (atom 12))) (imp (conj (imp (atom 12)
      (atom 18)) (imp (atom 18) (atom 12))) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _)))))))))))

theorem stage_18 :
    valid
      [(atom 2),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_19 :
    ¬valid
      [(atom 2)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(atom 2),
       (conj (conj (atom 12) (atom 15)) (imp (atom 18) bot))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(atom 2),
       (conj (conj (imp (atom 2) bot) (atom 12)) (atom 18))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_23 :
    ¬valid
      [(atom 2),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_24 :
    valid
      [(imp (atom 18) (atom 15)),
       (atom 2),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 2) (atom 18))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.tail _ (.head _))) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_25 :
    ¬valid
      [(imp (atom 18) (atom 15)),
       (atom 2)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 2) (atom 18))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(imp (atom 18) (atom 15)),
       (atom 2),
       (conj (conj (atom 12) (atom 15)) (imp (atom 18) bot))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(imp (atom 18) (atom 15)),
       (atom 2),
       (conj (conj (imp (atom 2) bot) (atom 12)) (atom 18))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem stage_29 :
    ¬valid
      [(imp (atom 18) (atom 15)),
       (atom 2),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 2) (atom 18))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(atom 2),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 2) (atom 18))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.head _))) (.use (.head _)))))))

theorem stage_31 :
    ¬valid
      [(atom 2),
       (conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 2) (atom 18))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (conj (atom 0) (atom 15))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 0) (atom 15))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (conj (conj (atom 12) (atom 15)) (imp (atom 18) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (conj (conj (imp (atom 2) bot) (atom 12)) (atom 18))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (conj (atom 0) (atom 15))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_38 :
    valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (conj (atom 0) (atom 15)),
       (atom 2)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18))]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (atom 2)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (conj (conj (atom 12) (atom 15)) (imp (atom 18) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (conj (conj (imp (atom 2) bot) (atom 12)) (atom 18))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (conj (atom 0) (atom 15)),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (conj (imp (atom 2) (atom 12)) (imp (atom 12) (atom 2)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (conj (imp (atom 2) (atom 12)) (imp (atom 12) (atom 2))),
       (atom 19)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (conj (imp (atom 2) (atom 12)) (imp (atom 12) (atom 2))),
       (atom 19),
       (atom 21)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (atom 19),
       (atom 21),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7, 7, 0, 7] rfl

theorem stage_50 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 2) (atom 18)),
       (atom 19),
       (atom 21),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (atom 21),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_52 :
    ¬valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 18) (atom 15)),
       (imp (atom 18) (atom 2)),
       (atom 19),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (conj (imp (atom 2) (atom 12)) (imp (atom 12) (atom 2))),
       (imp (atom 2) bot)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(conj (atom 0) (atom 15)),
       (conj (imp (atom 12) (atom 0)) (imp (atom 0) (atom 12))),
       (imp (atom 2) (atom 18)),
       (atom 2)]
      (conj (imp (atom 12) (atom 18)) (imp (atom 18) (atom 12))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.head _))) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(atom 2),
       (conj (conj (imp (atom 2) bot) (atom 12)) (atom 18))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))

end Tests.Persistence.PrivateLanguage
