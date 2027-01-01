module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Apperception (050)

A fork delivers earlier contents to L and R. Each accesses a new occurrence of their own at the
same time. Only these recipients can cover the resulting collection. Joint synthesis means one
possible act covering it. The model omits reflective awareness and persistence of substance.

 0  a  L inherits all earlier contents
 1  b  R inherits all earlier contents
 5  f  L can fuse available contents
 6  g  R can fuse available contents
11  l  L can synthesize all occurrences
17  r  R can synthesize all occurrences
23  x  L accesses R’s new occurrence
24  y  R accesses L’s new occurrence
-/

namespace Tests.Persistence.Apperception

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 47 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (conj (conj (atom 0) (atom 5)) (conj (atom 1) (atom 6))) :=
  (.both (.both (.unpack (.head _) (.use (.head _))) (.unpack (.tail _ (.head _)) (.use (.head
    _)))) (.both (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.use
    (.tail _ (.head _))))))

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (conj (conj (atom 0) (atom 5)) (conj (atom 1) (atom 6))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (atom 5) (atom 6))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (atom 5) (atom 6))]
      (conj (conj (atom 0) (atom 5)) (conj (atom 1) (atom 6))) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (atom 5) (atom 6))]
      (disj (conj (atom 0) (atom 5)) (conj (atom 1) (atom 6))) :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.take_left (.both (.use (.tail _ (.head _))) (.use (.head _)))) (.take_right (.both (.use
    (.tail _ (.tail _ (.head _)))) (.use (.head _))))))

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (atom 5) (atom 6))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_9 :
    valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (atom 5) (atom 6))]
      (disj (conj (atom 0) (atom 5)) (conj (atom 1) (atom 6))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _
    (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.head _))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.take_left (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))))))))
    (.take_right (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.take_left (.both (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.use (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head
    _))))))))))))))))))))))

theorem stage_10 :
    valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_left (.use (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_right (.use
    (.head _))))))))))))))))))

theorem stage_11 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (conj (disj (atom 11) (atom 17)) (imp (conj (atom 11) (atom 17)) bot)) :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_12 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_left (.use (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_right (.use (.head
    _)))))))))))))))))))

theorem stage_13 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (conj (disj (atom 11) (atom 17)) (imp (conj (atom 11) (atom 17)) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_left (.use (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_right (.use (.head
    _))))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))))))))))))))

theorem stage_14 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (disj (atom 11) (atom 17)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_15 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (conj (disj (atom 11) (atom 17)) (imp (conj (atom 11) (atom 17)) bot)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_16 :
    valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head
    _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.use (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.use (.head
    _))))))))))))))))))

theorem stage_17 :
    valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (conj (disj (atom 11) (atom 17)) (imp (conj (atom 11) (atom 17)) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.use (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.use
    (.head _)))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _))))))))))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (disj (atom 11) (atom 17)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (conj (disj (atom 11) (atom 17)) (imp (conj (atom 11) (atom 17)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (conj (conj (imp (disj (atom 11) (atom 17)) (disj (atom 23) (atom 24))) (imp (disj (atom 23)
      (atom 24)) (disj (atom 11) (atom 17)))) (conj (imp (conj (atom 11) (atom 17)) (conj (atom
      23) (atom 24))) (imp (conj (atom 23) (atom 24)) (conj (atom 11) (atom 17))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.take_right (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.take_left (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.use
    (.head _))))))))))))))))))) (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head _))))))))))
    (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))))))))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))))))))))))

theorem stage_21 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      (conj (conj (imp (disj (atom 11) (atom 17)) (disj (atom 23) (atom 24))) (imp (disj (atom 23)
      (atom 24)) (disj (atom 11) (atom 17)))) (conj (imp (conj (atom 11) (atom 17)) (conj (atom
      23) (atom 24))) (imp (conj (atom 23) (atom 24)) (conj (atom 11) (atom 17))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.take_right (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_left
    (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _))
    (.take_right (.use (.head _)))))))))))))))))))) (.both (.intro_imp (.both (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.use (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head
    _)))))))))) (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))) (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))))))

theorem stage_23 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (atom 5) (atom 6))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (atom 5) (atom 6))]
      (conj (conj (imp (disj (atom 11) (atom 17)) (disj (atom 23) (atom 24))) (imp (disj (atom 23)
      (atom 24)) (disj (atom 11) (atom 17)))) (conj (imp (conj (atom 11) (atom 17)) (conj (atom
      23) (atom 24))) (imp (conj (atom 23) (atom 24)) (conj (atom 11) (atom 17))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.take_right (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.take_left (.use (.head _))))) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.take_right (.use (.head _))))))))))))))))))) (.both (.intro_imp (.both (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.use (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head
    _)))))))))) (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))))))))))

theorem stage_25 :
    valid
      [(conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.take_left (.use (.head _))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.take_right
    (.use (.head _)))))))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (conj (conj (conj (conj (conj (conj (atom 0) (atom 1)) (imp (atom 23) bot)) (imp (atom 24)
         bot)) (atom 5)) (atom 6)) (imp (atom 11) bot)) (imp (atom 17) bot))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (conj (atom 11) (imp (atom 23) bot)) (conj (atom 17) (imp (atom 24) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.use (.head _)))))))))))

theorem stage_30 :
    ¬valid
      [(conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_31 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.take_left (.use (.head _))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.take_right
    (.use (.head _)))))))))))))))))

theorem stage_32 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24))]
      (disj (atom 11) (atom 17)) :=
  counter [0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (conj (conj (conj (conj (conj (conj (atom 0) (atom 1)) (imp (atom 23) bot)) (imp (atom 24)
         bot)) (atom 5)) (atom 6)) (imp (atom 11) bot)) (imp (atom 17) bot))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (conj (atom 11) (imp (atom 23) bot)) (conj (atom 17) (imp (atom 24) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _)))))))))))

theorem stage_36 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (atom 5) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (atom 5) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_43 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (conj (atom 5) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 9 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.take_left
    (.use (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.take_right (.use (.head
    _)))))))))))))))))

theorem menu_2 :
    valid
      [(conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17)))),
       (disj (conj (atom 11) (imp (atom 23) bot)) (conj (atom 17) (imp (atom 24) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.use (.head _)))))))))))

theorem menu_3 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (atom 5) (atom 6)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.take_left (.use
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.take_right (.use
    (.head _))))))))))))))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6))),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.head _)) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_right (.use (.head
    _))))))))))))))))))

theorem menu_5 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6))),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.head _)) (.take_left (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.take_right (.use
    (.head _)))))))))))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (atom 5) (atom 6)),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.take_left (.use
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.take_right (.use (.head _))))))))))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (atom 5) (atom 6)),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.take_left (.use (.head _)))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.take_right (.use (.head _)))))))))))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6))),
       (disj (atom 23) (atom 24)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.use (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.use (.head
    _)))))))))))))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 23) (atom 0)) (imp (atom 24) (atom 1))),
       (conj (imp (atom 23) (atom 5)) (imp (atom 24) (atom 6))),
       (conj (disj (atom 23) (atom 24)) (imp (conj (atom 23) (atom 24)) bot)),
       (conj (conj (imp (atom 11) (conj (atom 0) (conj (atom 23) (atom 5)))) (imp (conj (atom 0) (conj
         (atom 23) (atom 5))) (atom 11))) (conj (imp (atom 17) (conj (atom 1) (conj (atom 24)
         (atom 6)))) (imp (conj (atom 1) (conj (atom 24) (atom 6))) (atom 17))))]
      (disj (atom 11) (atom 17)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.take_left (.use (.head _))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.use
    (.head _))))))))))))))))))

end Tests.Persistence.Apperception
