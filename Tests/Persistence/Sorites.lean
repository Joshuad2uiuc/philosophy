module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Sorites (052)

Ten counts as a heap at home, where the judge says yes. A comparison practice may move its first
heap to eleven. Only the comparison answer varies.

 0  a  threshold moves to eleven
 1  b  practice is nearby
 2  c  cue signals a move
 3  d  judge attends to cue
 4  e  judge answers
 5  f  judge would select yes if answering
-/

namespace Tests.Persistence.Sorites

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 42 -/

theorem stage_1 :
    valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (atom 5)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  (.both (.use (.tail _ (.head _))) (.both (.use (.tail _ (.tail _ (.head _)))) (.both (.intro_imp
    (.use (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))

theorem stage_2 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5)))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_3 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_4 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 3)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_5 :
    valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 3)]
      (imp (atom 1) (imp (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  (.intro_imp (.intro_imp (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))))))))))
    (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.absurd (.head _)))))))

theorem stage_6 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 3)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_7 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 3)]
      (imp (atom 1) (imp (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  counter [0, 7, 7, 7, 7, 0] rfl

theorem stage_8 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 3)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_9 :
    valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 3)]
      (imp (atom 1) (imp (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  (.intro_imp (.intro_imp (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.head _)))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))

theorem stage_10 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_11 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (atom 1) (imp (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  counter [7, 7, 7, 0, 7, 7] rfl

theorem stage_12 :
    ¬valid
      [(atom 1),
       (imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 0, 0] rfl

theorem stage_13 :
    valid
      [(atom 1),
       (imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (atom 1) (imp (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  (.intro_imp (.intro_imp (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _)))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.head _)))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.use
    (.head _)))))))))

theorem stage_14 :
    ¬valid
      [(atom 1),
       (imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (atom 1) (conj (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  counter [7, 7, 7, 7, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(atom 1),
       (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_16 :
    ¬valid
      [(atom 1),
       (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (atom 1) (conj (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  counter [0, 7, 0, 0, 0, 7] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 0, 7, 7, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (imp (atom 1) (conj (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  counter [0, 7, 0, 0, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (atom 1) (atom 3))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 0, 7, 7, 7, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (atom 1) (atom 3))]
      (imp (atom 1) (conj (atom 4) (conj (imp (atom 5) (imp (atom 0) bot)) (imp (imp (atom 0) bot)
      (atom 5))))) :=
  (.intro_imp (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _))))) (.both (.intro_imp (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.use (.head
    _)))))))))

theorem stage_21 :
    ¬valid
      [(imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 0),
       (atom 1)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 7, 7, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [0, 0, 7, 7, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(atom 0),
       (atom 1)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [7, 7, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom 5) bot))))]
      bot :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_25 :
    valid
      [(imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 5)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _))))))))))))

theorem stage_26 :
    ¬valid
      [(imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 0),
       (atom 1)]
      bot :=
  counter [7, 7, 7, 7, 0, 0] rfl

theorem stage_27 :
    valid
      [(atom 4),
       (atom 5),
       (atom 0),
       (atom 1)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.both (.use (.head _)) (.both (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))))))

theorem stage_28 :
    ¬valid
      [(atom 4),
       (atom 5)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  counter [0, 0, 0, 0, 7, 7] rfl

theorem stage_29 :
    valid
      [(atom 4),
       (atom 5),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom 5) bot))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.use (.head _))))))

theorem stage_30 :
    ¬valid
      [(atom 4),
       (atom 5),
       (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 5)))]
      bot :=
  counter [7, 7, 0, 0, 7, 7] rfl

theorem stage_31 :
    ¬valid
      [(atom 4),
       (atom 5),
       (atom 0),
       (atom 1)]
      bot :=
  counter [7, 7, 0, 0, 7, 7] rfl

theorem stage_32 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (atom 5)]
      bot :=
  counter [7, 7, 0, 0, 7, 7] rfl

theorem stage_33 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5)))]
      bot :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_34 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2))]
      bot :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_35 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (imp (atom 0) (atom 2)),
       (atom 3)]
      bot :=
  counter [0, 7, 7, 7, 7, 0] rfl

theorem stage_37 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 1),
       (atom 4),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_39 :
    ¬valid
      [(atom 1),
       (imp (imp (atom 3) bot) (imp (atom 4) bot)),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 7, 7, 7, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 1),
       (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 7, 7, 7, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 0, 7, 7, 7, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 2) (atom 3)) bot)) (imp (imp (conj (atom 2) (atom 3)) bot)
         (atom 5))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (atom 1) (atom 3))]
      bot :=
  counter [7, 0, 7, 7, 7, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(atom 0),
       (atom 1),
       (atom 4),
       (atom 5)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  (.both (.use (.tail _ (.head _))) (.both (.use (.tail _ (.tail _ (.head _)))) (.both (.intro_imp
    (.use (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))

theorem menu_2 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (atom 5),
       (atom 3)]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  (.both (.use (.tail _ (.head _))) (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _)))) (.both (.intro_imp (.use (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))

theorem menu_3 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4))),
       (atom 5),
       (imp (atom 1) (atom 3))]
      (conj (atom 1) (conj (atom 4) (conj (imp (atom 5) (atom 0)) (imp (atom 0) (atom 5))))) :=
  (.both (.use (.tail _ (.head _))) (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.both (.intro_imp
    (.use (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))

end Tests.Persistence.Sorites
