module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Incommensurability (053)

One novel body in one application. The source takes wandering bodies and fixed stars to exclude
each other. Permission to combine the proposed expressions concerns the target rules across
applications, beyond this body's classification.

 0  a  old wanderer
 1  b  old fixed star
 2  c  first rendering applies
 3  d  second rendering applies
 4  e  target permits combining both on some body
 5  f  both renderings are primitive kinds
 6  g  renderings listed under different headings on the chart
 7  h  application cue available
-/

namespace Tests.Persistence.Incommensurability

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 55 -/

theorem stage_1 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _)))))))))))

theorem stage_2 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4))]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7] rfl

theorem stage_3 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _)))))))))))

theorem stage_4 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5)]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 7] rfl

theorem stage_5 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (atom 6)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _)))))))))))

theorem stage_6 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (atom 6)]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_7 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _)))))))))))

theorem stage_8 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (atom 4) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _)))))))

theorem stage_9 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _)))))))))))

theorem stage_10 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [0, 7, 7, 7, 7, 0, 7, 0] rfl

theorem stage_12 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (atom 4) bot) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_13 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (imp (atom 4) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_14 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (atom 6) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head _)) (.use
    (.head _))))))

theorem stage_15 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (atom 6) (imp (atom 4) bot))]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (imp (atom 4) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_16 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head _)) (.use
    (.head _))))))

theorem stage_17 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7)]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (imp (atom 4) bot)) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.intro_imp (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.head _)) (.use (.head _))))))

theorem stage_18 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (atom 5) (atom 6)),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))))))))

theorem stage_19 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (atom 5) (atom 6)),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7)]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (imp (atom 4) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_20 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (atom 5) (atom 6)),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7),
       (atom 5)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_21 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (atom 5) (atom 6)),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7),
       (atom 5)]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (imp (atom 4) bot)) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.intro_imp (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_22 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.head _) (.use (.head _)))))))))))

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [7, 0, 7, 7, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [0, 7, 7, 7, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (atom 2) (imp (atom 3) bot)) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0] rfl

theorem stage_26 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (conj (conj (atom 5) (atom 6)) (atom 4))]
      bot :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))))

theorem stage_27 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (conj (atom 2) (atom 3))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.head _) (.use (.head _))))))))))

theorem stage_28 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [7, 0, 7, 7, 7, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [0, 7, 7, 7] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (atom 2) (imp (atom 3) bot)) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (conj (conj (atom 5) (atom 6)) (atom 4))]
      bot :=
  (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))

theorem stage_33 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (atom 2) (atom 3))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))

theorem stage_34 :
    valid
      [(imp (atom 6) (imp (atom 4) bot)),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))

theorem stage_35 :
    ¬valid
      [(imp (atom 6) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [0, 0, 7, 7, 7, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 6) (imp (atom 4) bot)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (atom 2) (imp (atom 3) bot)) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0] rfl

theorem stage_38 :
    valid
      [(imp (atom 6) (imp (atom 4) bot)),
       (conj (conj (atom 5) (atom 6)) (atom 4))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))

theorem stage_39 :
    valid
      [(imp (atom 6) (imp (atom 4) bot)),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (conj (atom 2) (atom 3))]
      bot :=
  (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _)))))

theorem stage_40 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (imp (conj (atom 0) (atom 1)) bot)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  counter [0, 0, 7, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (atom 2) (imp (atom 3) bot)) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0] rfl

theorem stage_44 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (conj (conj (atom 5) (atom 6)) (atom 4))]
      bot :=
  (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))

theorem stage_45 :
    valid
      [(conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (imp (conj (atom 0) (atom 1)) bot),
       (conj (atom 2) (atom 3))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))))))

theorem stage_46 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (atom 6)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_49 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_50 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_52 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (atom 6) (imp (atom 4) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_53 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_54 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (atom 5) (atom 6)),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_55 :
    ¬valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (imp (conj (atom 2) (atom 3)) (atom 4)),
       (imp (atom 5) (atom 6)),
       (imp (atom 6) (imp (atom 4) bot)),
       (atom 7),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 7, 7] rfl

/- Assumption menu certificates · 8 -/

theorem menu_1 :
    valid
      [(imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 6),
       (imp (atom 6) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.use (.head _))))))

theorem menu_2 :
    valid
      [(imp (atom 6) (imp (atom 4) bot)),
       (conj (conj (atom 5) (atom 6)) (atom 4))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))

theorem menu_3 :
    valid
      [(imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (atom 6),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem menu_4 :
    valid
      [(imp (conj (atom 5) (atom 6)) (imp (atom 4) bot)),
       (conj (conj (atom 5) (atom 6)) (atom 4))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _))))))))

theorem menu_5 :
    valid
      [(imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (imp (atom 5) (atom 6)),
       (imp (conj (atom 5) (atom 6)) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem menu_6 :
    valid
      [(imp (conj (atom 2) (atom 3)) (atom 4)),
       (atom 5),
       (imp (atom 5) (atom 6)),
       (imp (atom 6) (imp (atom 4) bot))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.use (.head _)))))))

theorem menu_7 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _)))))))))))

theorem menu_8 :
    valid
      [(imp (conj (atom 0) (atom 1)) bot),
       (imp (atom 7) (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (atom 7)]
      (imp (conj (atom 2) (atom 3)) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))

end Tests.Persistence.Incommensurability
