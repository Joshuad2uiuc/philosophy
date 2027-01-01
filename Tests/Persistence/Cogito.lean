module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Cogito (002)

One present token representing a past thought when memory content is supplied. Attribution
concerns the same center at both dates. A recorded reason tracks citation only. No psychological
account of assent is assumed.

 4  e  center exists now
 5  f  memory source faithful
11  l  live conception now
12  m  memory content presented
14  o  current token assigned to center
15  p  center thought then
17  r  rule recognized beforehand
19  t  center existed then
20  u  trace explicitly invokes that prior rule
-/

namespace Tests.Persistence.Cogito

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15))]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (atom 20)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (atom 20),
       (atom 11)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (atom 20),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))))

theorem stage_6 :
    valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))))

theorem stage_7 :
    valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))

theorem stage_8 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14)]
      (conj (atom 4) (atom 19)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      (atom 4) :=
  (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))

theorem stage_10 :
    valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      (conj (atom 4) (atom 19)) :=
  (.both (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))

theorem stage_11 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      (atom 4) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.use (.head _)))))

theorem stage_12 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      (conj (atom 4) (atom 19)) :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(imp (conj (conj (atom 11) (atom 14)) (atom 20)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(imp (conj (conj (atom 11) (atom 14)) (atom 20)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 20),
       (atom 11),
       (atom 14),
       (atom 5)]
      (atom 4) :=
  (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _)))))))

theorem stage_15 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (atom 12),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.use (.head _)))))

theorem stage_16 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4))]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(atom 12),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (conj (conj (atom 12) (conj (atom 11) (atom 14))) (conj (conj (atom 17) (imp (atom 20) bot)) (conj
         (atom 4) (imp (atom 19) bot))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (conj (conj (atom 11) (atom 14)) (imp (atom 4) bot))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _))))))))

theorem stage_20 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (atom 12),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 11),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 12),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.use (.head _)))))

theorem stage_22 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (conj (atom 12) (atom 5)) (atom 15))]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(atom 12),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (conj (conj (atom 12) (conj (atom 11) (atom 14))) (conj (conj (atom 17) (imp (atom 20) bot)) (conj
         (atom 4) (imp (atom 19) bot))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (conj (conj (atom 11) (atom 14)) (imp (atom 4) bot))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.use (.head _))))))))

theorem stage_26 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 12),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (atom 11),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_28 :
    ¬valid
      [(atom 11),
       (atom 14)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (atom 11),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 12),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.use (.head _)))))

theorem stage_31 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15))]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(atom 12),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (conj (conj (atom 12) (conj (atom 11) (atom 14))) (conj (conj (atom 17) (imp (atom 20) bot)) (conj
         (atom 4) (imp (atom 19) bot))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (conj (conj (atom 11) (atom 14)) (imp (atom 4) bot))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_35 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 12),
       (atom 11),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (atom 20)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (atom 20),
       (atom 11)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (atom 20),
       (atom 11),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 17),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(atom 12),
       (imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7, 0, 7, 7, 0, 0, 0, 7, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(imp (conj (conj (atom 11) (atom 14)) (atom 20)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (imp (atom 20) bot),
       (atom 11),
       (atom 14),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(imp (conj (conj (atom 11) (atom 14)) (atom 20)) (atom 4)),
       (imp (atom 15) (atom 19)),
       (imp (atom 20) (atom 17)),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 20),
       (atom 11),
       (atom 14),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7, 0, 0, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_2 :
    valid
      [(imp (conj (atom 11) (atom 14)) (atom 4)),
       (conj (conj (atom 11) (atom 14)) (imp (atom 4) bot))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _))))))))

theorem menu_3 :
    valid
      [(imp (conj (conj (atom 11) (atom 14)) (atom 20)) (atom 4)),
       (atom 20),
       (atom 11),
       (atom 14)]
      (atom 4) :=
  (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use
    (.head _)))))))

end Tests.Persistence.Cogito
