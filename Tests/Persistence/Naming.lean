module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Naming (034)

Root and two alternatives are accessible. A property holds of the name at root and left, of the
moving teacher at root and right. A world marker applies equally to either individual there. Test
two existential modal conjunctions.

 0  a  marked positive property possible for name
 1  b  marked positive property possible for description
 2  c  marked negative property possible for name
 3  d  marked negative property possible for description
10  k  description anchored to actual teacher
11  l  left marked
17  r  root marked
19  t  right marked
-/

namespace Tests.Persistence.Naming

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 55 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (imp (atom 11) bot) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (disj (atom 11) (atom 19))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (atom 19))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (atom 19))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 2) (atom 3))
      (imp (atom 3) (atom 2)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _)))))))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))

theorem stage_5 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.tail _ (.head
    _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head
    _) (.use (.head _)))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.tail _ (.head _)) (.use (.head _))))))))))))))))))))))))))

theorem stage_6 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 2) (atom 3))
      (imp (atom 3) (atom 2)))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (conj (atom 0) (imp (atom 1) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.tail _ (.head _)) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.use (.head _)))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.tail _ (.head _)) (.use (.head
    _))))))))))))))))))))))

theorem stage_8 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.tail _
    (.head _)) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use (.tail _ (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))
    (.head _) (.absurd (.head _))) (.use (.head _))))))))) (.use (.head _))))))))))))))))))))))

theorem stage_9 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (conj (atom 0) (imp (atom 1) bot)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(imp (atom 10) bot),
       (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_11 :
    valid
      [(imp (atom 10) bot),
       (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.absurd (.head _))))
    (.unpack (.head _) (.use (.tail _ (.head _))))))))) (.use (.head _)))))))))))))

theorem stage_12 :
    ¬valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (atom 10)) (imp (atom 10)
      (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (disj (atom 10) (imp (atom 10) bot))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (atom 10)) (imp (atom 10)
      (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))) :=
  (.both (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.nested (.head
    _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _)))) (.unpack (.head
    _) (.use (.tail _ (.head _))))))))) (.absurd (.head _)))))))))))))) (.intro_imp (.both
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.absurd (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd (.head _))))))))))))

theorem stage_16 :
    ¬valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (atom 10)) (imp (atom 10)
      (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_17 :
    valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (imp (imp (imp (atom 10) bot) bot) (atom 10))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (atom 10)) (imp (atom 10)
      (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))) :=
  (.both (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.use (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use (.tail _ (.head
    _))))))))) (.use (.head _)))))) (.use (.head _))))))))))) (.intro_imp (.both (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.absurd (.head _)))))))))))))

theorem stage_18 :
    ¬valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 11) bot) bot) (atom 11)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (atom 10)) (imp (atom 10)
      (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_19 :
    valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (imp (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (atom 10)) (imp
      (atom 10) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))) bot) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.nested (.head _) (.intro_imp (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.use (.head _))) (.unpack (.head
    _) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.absurd (.head _))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.both (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head
    _))))))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail _
    (.head _)))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.head _)) (.absurd (.head _)))))) (.absurd (.head _)))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.nested (.tail _ (.head _)) (.intro_imp (.both (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.absurd (.head _)))))))
    (.unpack (.head _) (.use (.tail _ (.head _)))))))))) (.absurd (.head _))))) (.nested (.tail _
    (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head
    _)))))) (.use (.head _))))))))))))))

theorem stage_20 :
    ¬valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (atom 10)) (imp (atom 10)
      (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (disj (atom 10) (conj (imp
      (atom 11) (atom 19)) (imp (atom 19) (atom 11))))) (imp (disj (atom 10) (conj (imp (atom 11)
      (atom 19)) (imp (atom 19) (atom 11)))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom
      2))))) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (disj (atom 10) (imp (atom 10) bot))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (disj (atom 10) (conj (imp
      (atom 11) (atom 19)) (imp (atom 19) (atom 11))))) (imp (disj (atom 10) (conj (imp (atom 11)
      (atom 19)) (imp (atom 19) (atom 11)))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom
      2))))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.take_left (.use
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head
    _) (.take_left (.use (.head _)))) (.unpack (.head _) (.take_right (.both (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.take_left (.use (.head _)))) (.unpack (.head _) (.take_right (.both (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.absurd (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.absurd (.head _))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_24 :
    ¬valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (disj (atom 10) (conj (imp
      (atom 11) (atom 19)) (imp (atom 19) (atom 11))))) (imp (disj (atom 10) (conj (imp (atom 11)
      (atom 19)) (imp (atom 19) (atom 11)))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom
      2))))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 10) bot) bot) (atom 10)),
       (imp (imp (imp (atom 11) bot) bot) (atom 11)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (disj (atom 10) (conj (imp
      (atom 11) (atom 19)) (imp (atom 19) (atom 11))))) (imp (disj (atom 10) (conj (imp (atom 11)
      (atom 19)) (imp (atom 19) (atom 11)))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom
      2))))) :=
  counter [7, 7, 2, 2, 0, 0, 0, 0, 0, 0, 4, 7, 0, 0, 0, 0, 0, 7, 0, 2] rfl

theorem stage_26 :
    valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (imp (conj (imp (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) (disj (atom 10)
      (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))))) (imp (disj (atom 10) (conj (imp
      (atom 11) (atom 19)) (imp (atom 19) (atom 11)))) (conj (imp (atom 2) (atom 3)) (imp (atom 3)
      (atom 2))))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.two_rules (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.nested (.head
    _) (.intro_imp (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.use (.head _))) (.unpack (.head
    _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.nested (.head _) (.intro_imp (.both (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.absurd (.head _))))))))))))))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.both (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.tail _ (.head _)) (.use
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.absurd (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.use (.head _)))))))))) (.use (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head
    _)))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.cases_on_or (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _)))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.use (.head _)))))))))
    (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.two_rules (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.take_left (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.nested (.head _) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested (.head _)
    (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.absurd (.head _))))))))))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.use (.head _)))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.both (.intro_imp (.cases_on_or (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head
    _))))))))))))))))

theorem stage_27 :
    valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (imp (atom 10) bot),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.tail _
    (.head _)) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use (.tail _ (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))))))) (.use (.head _))))))))))))))))))))))

theorem stage_28 :
    ¬valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (conj (imp (atom 10) bot) (conj (conj (atom 11) (atom 19)) (conj (conj (imp (atom 0) (atom 1))
         (imp (atom 1) (atom 0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (conj (atom 10) (disj (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) (imp (conj
         (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.absurd (.head _))))))))
    (.use (.head _))))) (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.tail _ (.head
    _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.absurd
    (.head _))))))) (.use (.head _)))))))))))))))))))))

theorem stage_32 :
    valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (imp (atom 10) bot),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.tail _
    (.head _)) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use (.tail _ (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))))))) (.use (.head _)))))))))))))))))))))

theorem stage_33 :
    valid
      [(imp (atom 10) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.tail _
    (.head _)) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use (.tail _ (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))))))) (.use (.head _))))))))))))))))))))))

theorem stage_34 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (conj (imp (atom 10) bot) (conj (conj (atom 11) (atom 19)) (conj (conj (imp (atom 0) (atom 1))
         (imp (atom 1) (atom 0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    valid
      [(imp (atom 10) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (conj (atom 10) (disj (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) (imp (conj
         (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))))

theorem stage_38 :
    valid
      [(imp (atom 10) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.tail _
    (.head _)) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use (.tail _ (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))))))) (.use (.head _)))))))))))))))))))))

theorem stage_39 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.use (.head _)))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.use
    (.head _)))))))))))))))))

theorem stage_40 :
    ¬valid
      [(imp (atom 10) bot)]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 10) bot) (conj (conj (atom 11) (atom 19)) (conj (conj (imp (atom 0) (atom 1))
         (imp (atom 1) (atom 0))) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    valid
      [(imp (atom 10) bot),
       (conj (atom 10) (disj (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) (imp (conj
         (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))

theorem stage_44 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.use (.head
    _))))))))))))))))

theorem stage_45 :
    valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot)))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or
    (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))))))))))) (.head _) (.use (.head _)))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use
    (.head _)))))))))))))))))))))))))))))

theorem stage_46 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot)))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or
    (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))))))) (.head _) (.use (.head _)))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head
    _))))))))))))))))))))))))))))

theorem stage_48 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (imp (atom 11) bot) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (disj (atom 11) (atom 19))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (atom 19))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(imp (atom 10) bot),
       (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(disj (atom 11) (atom 19)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3))))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (conj (atom 11) (imp (atom 19) bot))),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.use (.head _)))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.use
    (.head _)))))))))))))))))

theorem menu_2 :
    valid
      [(imp (atom 10) bot),
       (conj (atom 10) (disj (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) (imp (conj
         (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))

theorem menu_3 :
    valid
      [(conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1)))),
       (conj (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (conj (imp (atom 3) (disj (conj
         (atom 10) (atom 19)) (conj (imp (atom 10) bot) (atom 11)))) (imp (disj (conj (atom 10)
         (atom 19)) (conj (imp (atom 10) bot) (atom 11))) (atom 3)))),
       (conj (atom 10) (disj (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) (imp (conj
         (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2))) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.absurd (.head _))))))))
    (.use (.head _))))) (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.tail _ (.head
    _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.absurd
    (.head _))))))) (.use (.head _)))))))))))))))))))))

theorem menu_4 :
    valid
      [(imp (atom 10) bot),
       (conj (imp (atom 17) bot) (imp (conj (imp (atom 11) (atom 19)) (imp (atom 19) (atom 11))) bot)),
       (conj (conj (imp (atom 0) (disj (atom 17) (atom 11))) (imp (disj (atom 17) (atom 11)) (atom 0)))
         (conj (imp (atom 1) (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom 10)
         bot) (atom 19))))) (imp (disj (atom 17) (disj (conj (atom 10) (atom 11)) (conj (imp (atom
         10) bot) (atom 19)))) (atom 1))))]
      (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _) (.absurd (.head _)))) (.unpack
    (.head _) (.use (.tail _ (.head _)))))))))) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.absurd (.head _))) (.use
    (.head _))))))) (.use (.head _))))))))))))))))

end Tests.Persistence.Naming
