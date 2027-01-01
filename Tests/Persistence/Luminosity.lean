module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Luminosity (059)

The subject believes at the final cold moment. At the next, warm moment confidence has barely
changed. A strict and a permissive standard classify outright belief there. Safety is necessary
only.

 0  a  strict standard counts warm belief
 1  b  permissive standard counts warm belief
 2  c  same basis across the change
 3  d  attention at last cold moment
 4  e  in position to know then
 5  f  knows then
 6  g  confidence difference within fine tolerance
-/

namespace Tests.Persistence.Luminosity

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.use (.head _)))))))))))

theorem stage_2 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 7, 7, 7, 7, 7, 7] rfl

theorem stage_3 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      (atom 4) :=
  counter [0, 7, 7, 7, 0, 0, 7] rfl

theorem stage_4 :
    valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) :=
  (.both (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem stage_5 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 7, 7, 0, 7, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) :=
  counter [0, 7, 7, 0, 7, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 7, 7, 0, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot))]
      (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) :=
  counter [0, 7, 7, 0, 7, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 0, 7, 0, 7, 0, 7] rfl

theorem stage_10 :
    valid
      [(imp (atom 0) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot)),
       (atom 3)]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))))

theorem stage_11 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot)),
       (atom 3)]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 7, 7, 7, 7] rfl

theorem stage_12 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot)),
       (atom 3),
       (atom 0)]
      (imp (atom 4) bot) :=
  counter [7, 7, 0, 7, 7, 7, 7] rfl

theorem stage_13 :
    valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 1) (atom 6)) bot)),
       (atom 3),
       (atom 0)]
      (imp (atom 4) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))))))))

theorem stage_14 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 1) (atom 6)) bot)),
       (atom 3),
       (imp (atom 1) bot)]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 7, 7, 7, 7] rfl

theorem stage_15 :
    valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (atom 6) bot)),
       (atom 3),
       (imp (atom 1) bot)]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))

theorem stage_16 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4))]
      (imp (atom 4) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _)))))))))))

theorem stage_17 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4))]
      (imp (atom 4) bot) :=
  counter [0, 7, 7, 7, 7, 7, 7] rfl

theorem stage_19 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (conj (atom 2) (atom 6)) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_20 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))))

theorem stage_21 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (atom 4)]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.use (.head _))))))))))

theorem stage_22 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3)]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))))))))

theorem stage_23 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3)]
      (imp (atom 4) bot) :=
  counter [0, 7, 7, 7, 7, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (conj (atom 2) (atom 6)) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_26 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _)))))))))

theorem stage_27 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (atom 4)]
      bot :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))

theorem stage_28 :
    valid
      [(imp (atom 5) (imp (conj (atom 2) (atom 0)) bot)),
       (atom 0),
       (atom 2),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5))]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))))

theorem stage_29 :
    ¬valid
      [(imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 0] rfl

theorem stage_30 :
    ¬valid
      [(atom 0),
       (atom 2),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5))]
      (imp (atom 4) bot) :=
  counter [7, 0, 7, 7, 7, 7] rfl

theorem stage_31 :
    ¬valid
      [(imp (atom 5) (imp (conj (atom 2) (atom 0)) bot)),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (conj (atom 2) (atom 6)) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_32 :
    valid
      [(imp (atom 5) (imp (conj (atom 2) (atom 0)) bot)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_33 :
    valid
      [(imp (atom 5) (imp (conj (atom 2) (atom 0)) bot)),
       (atom 0),
       (atom 2),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (atom 4)]
      bot :=
  (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.use (.head _)))))))))

theorem stage_34 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3)]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _)))))))))))

theorem stage_35 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot))]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (conj (atom 2) (atom 6)) (atom 5)))]
      bot :=
  counter [0, 0, 7, 0, 7, 7, 7] rfl

theorem stage_37 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))

theorem stage_38 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (atom 4)]
      bot :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _))))))))))

theorem stage_39 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot))]
      bot :=
  counter [0, 7, 7, 7, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      bot :=
  counter [0, 7, 7, 7, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 2),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot)),
       (atom 3)]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot)),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot)),
       (atom 3),
       (atom 0)]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 1) (atom 6)) bot)),
       (atom 3),
       (atom 0)]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (conj (atom 1) (atom 6)) bot)),
       (atom 3),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (atom 4)),
       (imp (atom 5) (imp (atom 6) bot)),
       (atom 3),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7] rfl

/- Assumption menu certificates · 14 -/

theorem menu_1 :
    valid
      [(atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (atom 6) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(atom 2),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 6)) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 1) (atom 6)) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (atom 2),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.use (.head _)))))))))))

theorem menu_5 :
    valid
      [(atom 0),
       (atom 2),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 0)) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))))

theorem menu_6 :
    valid
      [(imp (atom 5) (imp (conj (atom 2) (atom 0)) bot)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem menu_7 :
    valid
      [(imp (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 5) (imp (conj (atom 1) (atom 6)) bot)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))))))

theorem menu_8 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))))

theorem menu_9 :
    valid
      [(imp (atom 0) (atom 1)),
       (atom 0),
       (atom 6),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 1) (atom 6)) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _)))))))))))

theorem menu_10 :
    valid
      [(imp (atom 0) (atom 1)),
       (atom 0),
       (atom 2),
       (atom 3),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (imp (atom 5) (imp (conj (atom 2) (atom 1)) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.use (.head _)))))))))))

theorem menu_11 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 1) bot),
       (atom 6),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))))

theorem menu_12 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 1) bot),
       (atom 3),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))))

theorem menu_13 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 1) bot),
       (imp (conj (atom 3) (atom 4)) (atom 5)),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))))

theorem menu_14 :
    valid
      [(imp (atom 0) (atom 1)),
       (imp (atom 1) bot),
       (atom 2),
       (conj (conj (atom 0) (atom 2)) (atom 5))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))))

end Tests.Persistence.Luminosity
