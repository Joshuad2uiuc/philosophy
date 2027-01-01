module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Bat (072)

Distinct reports for observed near and far qualities and an untested third quality. For each,
three specialist tokens separately enable recall, recognition and imagination. A composite token,
if present, supports all three. Tokens are tools for task performance, with no partial composites.
Whether their use amounts to first-person recall is open. Standpoint access is tested only at the
near echo.

 0  a  near composite available
 1  b  far composite available
 2  c  untested composite available
 5  f  far task succeeds
13  n  near task succeeds
18  s  near standpoint accessible
20  u  near quality grasped
23  x  near reports require integration
24  y  far reports require integration
-/

namespace Tests.Persistence.Bat

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 43 -/

theorem stage_1 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 20) (atom 18))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (imp (atom 24) bot)),
       (imp (atom 20) (atom 18))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_3 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (imp (atom 24) bot)),
       (imp (atom 20) (atom 18))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _))))))))

theorem stage_4 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _)))))))))

theorem stage_5 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18))]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _))))))))

theorem stage_6 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18))]
      (conj (conj (atom 0) (atom 1)) (atom 2)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_7 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _)))))))))

theorem stage_8 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot)]
      (conj (conj (atom 0) (atom 1)) (atom 2)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_9 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot)]
      (conj (conj (atom 0) (atom 1)) (imp (atom 2) bot)) :=
  (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _))))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem stage_10 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot)]
      (atom 20) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_11 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (imp (atom 18) bot)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _)))))))))

theorem stage_12 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (imp (atom 18) bot)]
      (atom 20) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_13 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (imp (atom 18) bot)]
      (conj (conj (atom 0) (atom 1)) (imp (atom 20) bot)) :=
  (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _))))))

theorem stage_14 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (atom 18)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _)))))))))

theorem stage_15 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (atom 18)]
      (conj (conj (atom 0) (atom 1)) (imp (atom 20) bot)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7] rfl

theorem stage_16 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (atom 18)]
      (atom 20) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_17 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (atom 18),
       (imp (conj (atom 0) (atom 18)) (atom 20))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _)))))))))

theorem stage_18 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (atom 18),
       (imp (conj (atom 0) (atom 18)) (atom 20))]
      (atom 20) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.use (.head _)))))))))))

theorem stage_19 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (imp (atom 20) (atom 18)),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.absurd (.head _))) (.use (.head _)))))))))

theorem stage_20 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (imp (atom 20) (atom 18))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_22 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (imp (atom 20) (atom 18)),
       (conj (conj (conj (atom 0) (atom 1)) (imp (atom 2) bot)) (conj (atom 13) (atom 5)))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (imp (atom 20) (atom 18)),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_24 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (imp (atom 20) (atom 18)),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_25 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (imp (atom 20) (atom 18)),
       (conj (atom 23) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.absurd (.head _))) (.use (.head _)))))))))

theorem stage_26 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (imp (atom 20) (atom 18))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 23) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (imp (atom 20) (atom 18)),
       (conj (conj (conj (atom 0) (atom 1)) (imp (atom 2) bot)) (conj (atom 13) (atom 5)))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (imp (atom 20) (atom 18)),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_30 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (imp (atom 20) (atom 18)),
       (conj (atom 23) (atom 24))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_31 :
    valid
      [(atom 18),
       (conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.absurd (.head _))) (.use (.head _)))))))))

theorem stage_32 :
    ¬valid
      [(atom 18)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _)))))))))

theorem stage_34 :
    ¬valid
      [(atom 18),
       (conj (conj (conj (atom 0) (atom 1)) (imp (atom 2) bot)) (conj (atom 13) (atom 5)))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    valid
      [(atom 18),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem stage_36 :
    ¬valid
      [(atom 18),
       (conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 20) (atom 18))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (imp (atom 24) bot)),
       (imp (atom 20) (atom 18))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (atom 18)]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (imp (atom 2) bot),
       (atom 18),
       (imp (conj (atom 0) (atom 18)) (atom 20))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 7 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (conj (atom 13) (atom 5)),
       (conj (atom 23) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _)))
    (.use (.head _)))))))))

theorem menu_2 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (atom 18),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))

theorem menu_3 :
    valid
      [(conj (atom 13) (atom 5)),
       (atom 18),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))

theorem menu_4 :
    valid
      [(conj (atom 23) (atom 24)),
       (atom 18),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))

theorem menu_5 :
    valid
      [(conj (conj (imp (atom 13) (disj (imp (atom 23) bot) (atom 0))) (imp (disj (imp (atom 23) bot)
         (atom 0)) (atom 13))) (conj (imp (atom 5) (disj (imp (atom 24) bot) (atom 1))) (imp (disj
         (imp (atom 24) bot) (atom 1)) (atom 5)))),
       (imp (atom 20) (atom 18)),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem menu_6 :
    valid
      [(conj (atom 13) (atom 5)),
       (imp (atom 20) (atom 18)),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem menu_7 :
    valid
      [(conj (atom 23) (atom 24)),
       (imp (atom 20) (atom 18)),
       (conj (atom 20) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

end Tests.Persistence.Bat
