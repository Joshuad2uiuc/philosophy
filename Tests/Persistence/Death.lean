module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Death (045)

One person has up to three continuations with fixed positive, negative and zero added value. A row
selects one nonempty evidence-compatible narrowing. Universal success over those selections means
each retains a possible gain. No time of felt harm is posited.

 1  b  adverse tail available
 6  g  gain available
13  n  neutral tail available
20  u  gain and adverse initially inseparable
21  v  gain and neutral initially inseparable
22  w  adverse and neutral initially inseparable
23  x  gain retained
24  y  adverse retained
25  z  neutral retained
-/

namespace Tests.Persistence.Death

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 44 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.absurd (.head _)))))))))))))

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (atom 20) (imp (atom 22) bot))]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (atom 20) (imp (atom 13) (atom 22)))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _)))))))))))))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (imp (atom 1) (conj (atom 20) (imp (atom 13) (atom 22))))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (imp (atom 1) (atom 20)) (imp (atom 13) (atom 21)))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.use (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))))))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (imp (atom 1) (atom 20)) (imp (atom 13) (atom 21)))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (imp (atom 1) (atom 20)) (imp (atom 13) (atom 21)))]
      (imp (atom 1) (atom 23)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.use (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _))))))))))))))))))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      (imp (atom 1) (atom 23)) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      (imp (conj (imp (atom 1) (atom 20)) (imp (atom 13) (conj (atom 22) (atom 20)))) (atom 23)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.use (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_15 :
    valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))))))))))))

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24))))))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (conj (conj (conj (conj (atom 6) (atom 1)) (imp (atom 13) bot)) (atom 20)) (atom 23)) (atom
         24))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (conj (conj (conj (atom 6) (atom 1)) (atom 20)) (atom 24)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (atom 20)]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.absurd (.head _)))))))))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (atom 20)]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (conj (conj (conj (conj (atom 6) (atom 1)) (imp (atom 13) bot)) (atom 20)) (atom 23)) (atom
         24))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (conj (conj (conj (atom 6) (atom 1)) (atom 20)) (atom 24)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (atom 20)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 20) (imp (atom 13) (atom 22)))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 20) (imp (atom 13) (atom 22)))]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 20) (imp (atom 13) (atom 22)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (atom 20)]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))))))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (atom 20)]
      (atom 23) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (conj (conj (conj (conj (atom 6) (atom 1)) (imp (atom 13) bot)) (atom 20)) (atom 23)) (atom
         24))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (conj (conj (conj (atom 6) (atom 1)) (atom 20)) (atom 24)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _))))))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (atom 20)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (atom 20)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (atom 20) (imp (atom 22) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (atom 20) (imp (atom 13) (atom 22)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (imp (atom 1) (conj (atom 20) (imp (atom 13) (atom 22))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (imp (atom 1) (atom 20)) (imp (atom 13) (atom 21)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20)))),
       (conj (imp (atom 1) (atom 20)) (imp (atom 13) (atom 21)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (atom 6),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 20) (conj (atom 6) (atom 1))) (conj (imp (atom 21) (conj (atom 6) (atom 13)))
         (imp (atom 22) (conj (atom 1) (atom 13))))),
       (conj (imp (conj (atom 20) (atom 21)) (atom 22)) (conj (imp (conj (atom 20) (atom 22)) (atom 21))
         (imp (conj (atom 21) (atom 22)) (atom 20))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

/- Assumption menu certificates · 12 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (atom 20) (imp (atom 13) (atom 22)))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (conj (conj (conj (atom 6) (atom 1)) (atom 20)) (atom 24)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (imp (atom 1) (atom 20)) (imp (atom 13) (atom 21)))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (atom 20) (imp (atom 13) (atom 22)))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.use (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _))))))))))))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (conj (conj (conj (atom 6) (atom 1)) (atom 20)) (atom 24)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (atom 20)]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.absurd (.head _)))))))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (conj (atom 20) (imp (atom 22) bot))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.absurd (.head _))))))))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (conj (imp (atom
         21) (conj (imp (atom 23) (atom 25)) (imp (atom 25) (atom 23)))) (imp (atom 22) (conj (imp
         (atom 24) (atom 25)) (imp (atom 25) (atom 24)))))),
       (imp (atom 1) (conj (atom 20) (imp (atom 13) (atom 22))))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _)) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head
    _)))))))))))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (atom 20)]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.absurd (.head _)))))))))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (atom 20) (imp (atom 22) bot))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.absurd (.head _))))))))))))))

theorem menu_11 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (imp (atom 1) (conj (atom 20) (imp (atom 13) (atom 22))))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _)) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head
    _)))))))))))))))

theorem menu_12 :
    valid
      [(conj (imp (atom 23) (atom 6)) (conj (imp (atom 24) (atom 1)) (imp (atom 25) (atom 13)))),
       (disj (atom 23) (disj (atom 24) (atom 25))),
       (conj (atom 6) (conj (atom 1) (imp (atom 13) bot))),
       (conj (imp (atom 20) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (atom 22)
         (conj (imp (atom 24) (atom 25)) (imp (atom 25) (atom 24))))),
       (conj (imp (atom 1) (atom 20)) (imp (atom 13) (atom 21)))]
      (atom 23) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd
    (.head _)))))))))))))))

end Tests.Persistence.Death
