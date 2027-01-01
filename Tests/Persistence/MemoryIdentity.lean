module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · MemoryIdentity (058)

Two distinct contemporaries L and R report the same boy’s punishment. Independent records may
trace either report to the event or to rehearsal. Each identity claim is assessed against the boy.
No general theory of memory is assumed.

 0  a  L reports recall
 1  b  R reports recall
 2  c  L has documented event trace
 3  d  R has documented event trace
 4  e  L rehearsed supplied details
 5  f  R rehearsed supplied details
 6  g  L is the boy grown up
 7  h  R is the boy grown up
 8  i  evidence suggests L witnessed another child
-/

namespace Tests.Persistence.MemoryIdentity

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 71 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))))))))

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7)))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 7, 7, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _))))))))))))))))

theorem stage_6 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _))))))))))))))))

theorem stage_7 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) bot) (imp (atom 5) bot)) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) bot) (imp (atom 5) bot)) bot)]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 7, 7, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot)]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 2, 4, 4, 2] rfl

theorem stage_11 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (disj (atom 4) (imp (atom 4) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.take_right (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))) (.use (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.take_left (.use (.head _)))))))))))))))))

theorem stage_12 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (disj (atom 5) (imp (atom 5) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.use (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right (.use (.head
    _)))))))))))))))))

theorem stage_13 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (disj (atom 6) (imp (atom 6) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.take_left (.use (.head _))) (.take_right (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))
    (.use (.head _)))))))))))))))))

theorem stage_14 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (disj (atom 7) (imp (atom 7) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.take_right (.use (.head _))) (.take_left (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))))))))))

theorem stage_15 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot))]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 2, 4, 4, 2] rfl

theorem stage_16 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7))]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 2, 4, 4, 2] rfl

theorem stage_17 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot)]
      (imp (imp (disj (atom 6) (atom 7)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.absurd
    (.head _))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.use (.head _)))))))))))))))))))

theorem stage_18 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot)]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 0, 7, 7, 0, 0, 7] rfl

theorem stage_21 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 6, 7, 0, 6, 6, 0] rfl

theorem stage_22 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 4) (imp (atom 4) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.take_right (.nested (.head _)
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))))
    (.use (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.take_left (.use (.head _))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.take_right (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _))))) (.use (.head _)))) (.step (.tail _ (.head _)) (.head _) (.take_left (.use (.head
    _)))))) (.take_right (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))) (.use (.head _)))))))))))))))))

theorem stage_23 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 7) (imp (atom 7) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.head
    _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _))
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.take_right
    (.use (.head _))) (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _))))))))) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.take_right (.use (.head _)))
    (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.use (.head _)))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.take_right
    (.use (.head _))) (.take_left (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.absurd
    (.head _))))))))))))))))))))

theorem stage_24 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 5) (imp (atom 5) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
    (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _)))) (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.take_right (.use
    (.head _)))))) (.take_left (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.take_left (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head
    _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.use (.head
    _))))))) (.step (.tail _ (.head _)) (.head _) (.take_right (.use (.head _)))))))))))))))))

theorem stage_25 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
    (.take_left (.use (.head _))) (.take_right (.nested (.tail _ (.head _)) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.use (.tail
    _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail
    _ (.head _))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _)))))) (.use (.head _)))))) (.take_left (.nested (.tail _ (.head _))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))))) (.use (.head _)))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.take_left (.use (.head _))) (.take_right (.nested (.tail _ (.head _)) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))) (.use
    (.head _)))))))))))))))))

theorem stage_26 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 5) (imp (atom 5) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.take_left (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))
    (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.take_right (.use (.head _)))))))
    (.step (.tail _ (.head _)) (.head _) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.use (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.take_right (.use (.head
    _)))))))))))))))))

theorem stage_27 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 6) (imp (atom 6) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.take_left (.use (.head _))) (.take_right
    (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))) (.use (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.take_left (.use (.head
    _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.take_left (.use (.head _))) (.take_right (.nested (.tail _ (.head
    _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))) (.use (.head _)))))))))))))))))

theorem stage_28 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 7) (imp (atom 7) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.use (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.take_right (.use (.head _))) (.take_left (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))) (.take_right (.use (.head _))) (.take_left (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.use (.head _)))))))) (.step
    (.tail _ (.head _)) (.head _) (.take_right (.use (.head _)))))))))))))))))

theorem stage_29 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot))]
      (disj (atom 6) (atom 7)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.take_left (.use (.head _))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.take_right (.use (.head _))) (.take_left (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.use (.head _)))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.take_left (.use (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.take_right (.use (.head _))) (.take_left (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail
    _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd (.head _))))) (.use (.head _))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _))))))))))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 7) (imp (atom 7) bot))]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 6, 7, 0, 6, 6, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 6) (imp (atom 6) bot))]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 6, 6, 0, 0, 6] rfl

theorem stage_32 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot))]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 2, 4, 4, 2] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7))]
      (disj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 2, 2, 4, 4, 2] rfl

theorem stage_34 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (imp (imp (disj (atom 6) (atom 7)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.absurd (.head _)))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.use (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _)))
    (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _)))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.absurd (.head _))))) (.nested (.tail _
    (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.absurd (.head _))))) (.use (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_35 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _)))) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))))))))

theorem stage_36 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5),
       (atom 8)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_38 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.use (.head
    _))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.use (.head _))))))))))))))))))))

theorem stage_39 :
    valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 0) (atom 1)),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))) (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))))))))

theorem stage_40 :
    ¬valid
      [(imp (conj (atom 6) (atom 7)) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 7, 7] rfl

theorem stage_42 :
    ¬valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (imp (atom 4) bot)) (conj (imp (atom 6) bot)
         (imp (atom 7) bot))))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 6) (atom 7))]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_44 :
    ¬valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 0) (atom 1)),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 7, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (atom 2) (imp (atom 3) bot)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (imp (atom 4) bot)) (conj (imp (atom 6) bot)
         (imp (atom 7) bot))))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 6) (atom 7))]
      bot :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))

theorem stage_49 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 7, 0] rfl

theorem stage_50 :
    valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 2)) (atom 6)),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))
    (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)))))))))))))

theorem stage_51 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 2)) (atom 6)),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_52 :
    ¬valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 2)) (atom 6)),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 7, 0] rfl

theorem stage_53 :
    valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (conj (atom 0) (atom 1)),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use
    (.head _))))))))))))) (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _))))))))))))))))))

theorem stage_54 :
    ¬valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (atom 2) (imp (atom 4) bot)) (conj (imp (atom 6) bot)
         (imp (atom 7) bot))))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_57 :
    valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (conj (atom 6) (atom 7))]
      bot :=
  (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))

theorem stage_58 :
    ¬valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (conj (atom 0) (atom 1)),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (atom 8) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_60 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7)))]
      bot :=
  counter [7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_61 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (atom 5)]
      bot :=
  counter [7, 7, 7, 0, 7, 7, 0, 0] rfl

theorem stage_62 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5))]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 7, 0] rfl

theorem stage_63 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5))]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 7, 0] rfl

theorem stage_64 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) bot) (imp (atom 5) bot)) bot)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_65 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 7, 0] rfl

theorem stage_66 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot)]
      bot :=
  counter [7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_67 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 7, 0] rfl

theorem stage_68 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 7, 0] rfl

theorem stage_69 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_70 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5),
       (atom 8)]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 0, 0, 7] rfl

theorem stage_71 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (disj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5),
       (imp (atom 8) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 7, 0, 0] rfl

/- Assumption menu certificates · 20 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (imp (conj (atom 0) (atom 2)) (atom 6)),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)))))))))))))

theorem menu_2 :
    valid
      [(imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 6) (atom 7))]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem menu_3 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (imp (conj (atom 0) (atom 2)) (atom 6)),
       (atom 5),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)))))))))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (imp (conj (atom 0) (atom 2)) (atom 6)),
       (conj (imp (atom 4) bot) (atom 5)),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head
    _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use
    (.head _))))))))))))))

theorem menu_5 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5)),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)))))))))))))))))

theorem menu_6 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.use (.head
    _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))))))))

theorem menu_7 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5)),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.use (.head _)))))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head _)))))))))))))))))))

theorem menu_8 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (atom 5),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.use
    (.head _))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head _))))))))))))))))))))

theorem menu_9 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))))))))

theorem menu_10 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2)))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.use (.head _))))) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _))))))))))))))))

theorem menu_11 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _))))))))))))))))

theorem menu_12 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.nested (.tail _ (.head _))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.use (.head _)))))))))))))))))

theorem menu_13 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) (atom 3)) (imp (atom 5) (atom 2))),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail
    _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head
    _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _))))))))))))))))))

theorem menu_14 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5)),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use
    (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _))))))))))))))))))

theorem menu_15 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (imp (atom 3) bot)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (atom 5),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head _))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _)))))))))))))))))))

theorem menu_16 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (imp (conj (atom 0) (atom 2)) (atom 6))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))))))))

theorem menu_17 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5))]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _))))))))))))))))

theorem menu_18 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (atom 6)) (imp (conj (conj (atom 1)
         (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (atom 5)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.nested (.tail _ (.head _))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail
    _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.use (.head _))))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head
    _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))))))))))

theorem menu_19 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (conj (imp (atom 4) bot) (atom 5)),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use
    (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _))))))))))))))))))

theorem menu_20 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 6) (atom 7)) bot),
       (conj (atom 2) (atom 3)),
       (conj (imp (conj (conj (conj (atom 0) (atom 2)) (imp (atom 4) bot)) (imp (atom 8) bot)) (atom 6))
         (imp (conj (conj (atom 1) (atom 3)) (imp (atom 5) bot)) (atom 7))),
       (imp (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))) bot),
       (atom 5),
       (imp (atom 8) bot)]
      (conj (atom 6) (imp (atom 7) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head _))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head
    _)) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.use (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.use (.head
    _))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail
    _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))))))))))))))))))))))

end Tests.Persistence.MemoryIdentity
