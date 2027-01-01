module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Preemption (068)

Suzy arrives at five and Billy actually arrives at nine. The comparison set always includes a
later arrival than five. It may reach five or four. Every arrival suffices immediately. A distinct
joint fracture at five is optional. Timing and manner are tested separately.

 3  d  some admitted variation advances breaking
10  k  observer resolves pattern differences
12  m  some admitted variation alters pattern
14  o  overtaking admitted
15  p  joint impact leaves a distinct pattern
19  t  tie admitted
21  v  observer registers a pattern difference
22  w  single Billy impact differs from single Suzy impact
-/

namespace Tests.Persistence.Preemption

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 44 -/

theorem stage_1 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (imp (atom 19) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _))))))))))

theorem stage_2 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot))]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot))]
      (imp (atom 3) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _)))))))

theorem stage_4 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot))]
      (conj (atom 12) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (atom 15)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_6 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (atom 15)]
      (conj (atom 12) (imp (atom 3) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_7 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (atom 15)]
      (conj (atom 21) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (atom 15),
       (atom 10)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_9 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (atom 15),
       (atom 10)]
      (conj (atom 21) (imp (atom 3) bot)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _))))))))

theorem stage_10 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (atom 15),
       (atom 10)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_11 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (atom 15),
       (atom 10)]
      (conj (atom 21) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_12 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (atom 15),
       (atom 10)]
      (conj (atom 3) (atom 21)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _)))))))))))))

theorem stage_13 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (imp (atom 15) bot),
       (atom 10)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (imp (atom 15) bot),
       (atom 10)]
      (conj (atom 3) (atom 21)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (imp (atom 15) bot),
       (atom 10),
       (atom 22)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 7, 7] rfl

theorem stage_16 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (imp (atom 15) bot),
       (atom 10),
       (atom 22)]
      (conj (atom 3) (atom 21)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _)))))))))))))))

theorem stage_17 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot),
       (atom 10),
       (atom 22)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_18 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot),
       (atom 10),
       (atom 22)]
      (conj (atom 3) (atom 21)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_19 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot),
       (atom 10),
       (atom 22)]
      (conj (conj (imp (atom 3) bot) (imp (atom 12) bot)) (imp (atom 21) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _))))))))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (imp (atom 14) (atom 19)),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (imp (atom 19) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3)))]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (imp (atom 19) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (conj (atom 19) (imp (atom 14) bot)) (conj (atom 12) (imp (atom 3) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 14) bot) (atom 3))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (imp (atom 14) (atom 19)),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (imp (atom 19) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3)))]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (imp (atom 19) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (conj (atom 19) (imp (atom 14) bot)) (conj (atom 12) (imp (atom 3) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 14) bot) (atom 3))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))

theorem stage_30 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (imp (atom 19) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21)))]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(imp (atom 19) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (conj (atom 19) (imp (atom 14) bot)) (conj (atom 12) (imp (atom 3) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_37 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (imp (atom 14) bot) (atom 3))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _
    (.head _)) (.head _) (.use (.head _))))))

theorem stage_38 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (atom 15)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (atom 15),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (atom 15),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 7, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (imp (atom 15) bot),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (atom 14),
       (imp (atom 15) bot),
       (atom 10),
       (atom 22)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 7, 7] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (imp (atom 21) (conj (atom 10) (atom 12))) (imp (conj (atom 10) (atom 12)) (atom 21))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot),
       (atom 10),
       (atom 22)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (conj (atom 19) (imp (atom 14) bot)),
       (imp (atom 15) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 14) bot) (atom 3))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))

theorem menu_3 :
    valid
      [(imp (atom 14) (atom 19)),
       (conj (imp (atom 3) (atom 14)) (imp (atom 14) (atom 3))),
       (conj (imp (atom 12) (disj (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22)))) (imp (disj
         (conj (atom 19) (atom 15)) (conj (atom 14) (atom 22))) (atom 12))),
       (imp (atom 19) bot)]
      (conj (imp (atom 3) bot) (imp (atom 12) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.use (.head _))))))))))

end Tests.Persistence.Preemption
