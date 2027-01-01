module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · TwinEarth (035)

One community has two labs. The novice defers to a single lab at each visit. True denotes H₂O and
false XYZ. Both kinds occur in the shared test scene. Local samples and lab standards may vary
independently.

 0  a  first lab selects H₂O
 1  b  second lab selects H₂O
 5  f  first visit follows first lab
 6  g  second visit follows first lab
20  u  first extension includes H₂O
21  v  second extension includes H₂O
23  x  first local stock H₂O
24  y  second local stock H₂O
-/

namespace Tests.Persistence.TwinEarth

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 76 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 6) (imp (atom 6) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_3 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 21) (imp (atom 21) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.absurd (.head _)))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.use (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.head _)) (.use (.head
    _))))))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _)))))))))))))))))))

theorem stage_4 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 20) (imp (atom 20) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use
    (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.head _)) (.use (.head
    _))))))))))))))))))))

theorem stage_5 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (disj (atom 20) (imp (atom 20) bot)),
       (disj (atom 21) (imp (atom 21) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _)
    (.tail _ (.head _)) (.use (.head _)))))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules
    (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _)
    (.tail _ (.head _)) (.use (.head _)))))))))))))))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 20) (imp (atom 20) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 21) (imp (atom 21) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (imp (imp (imp (atom 20) bot) bot) (atom 20)),
       (imp (imp (imp (atom 21) bot) bot) (atom 21))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))) (.use (.head _)))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))) (.use (.head
    _)))))))))))))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 21) bot) bot) (atom 21)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      (imp (imp (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))
    (.use (.head _))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))) (.use (.head
    _)))))))))))))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head
    _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _)))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.use (.head _)))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))))))

theorem stage_16 :
    valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.use (.head _)))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _
    (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.use (.head _)))))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))))))

theorem stage_17 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_19 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_21 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 6] rfl

theorem stage_22 :
    valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head
    _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd
    (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))) (.both
    (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.use (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.cases_on_or (.head
    _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.nested (.head _) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.absurd (.head _))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))) (.absurd (.head _)))))))))) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.nested (.head
    _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.absurd (.head
    _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))))))))))) (.absurd (.head _))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd (.head _)))) (.use
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.tail _
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))) (.absurd (.head _)))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd (.head
    _))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.absurd (.head _))))) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.absurd (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.absurd
    (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.absurd (.head _))))))))))))))))))) (.intro_imp (.curry_rule (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))) (.absurd (.head _)))) (.use (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))))))))))) (.use (.head _)))))))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.absurd (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.nested
    (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.absurd (.head _)))) (.absurd (.head _)))) (.absurd (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.absurd (.head _)))))))))))))))))))

theorem stage_23 :
    valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (disj (atom 21) (imp (atom 21) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head
    _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd
    (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))) (.both
    (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.use (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.absurd (.head _))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _))))) (.nested (.head
    _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.absurd (.head _))))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))) (.absurd
    (.head _)))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.absurd (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))))))))))) (.absurd (.head _))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd (.head _)))) (.use
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.tail _ (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))))) (.absurd (.head _))))))))))))))))))))))))) (.intro_imp
    (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.absurd (.head _)))) (.absurd (.head _)))) (.use (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.absurd (.head _)))))))) (.absurd (.head _)))) (.use (.head _)))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.absurd (.head _)))))
    (.absurd (.head _)))) (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _))))
    (.absurd (.head _)))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail _
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))
    (.absurd (.head _)))))))) (.absurd (.head _)))) (.use (.head _))))) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.absurd (.head _))))) (.absurd (.head _)))) (.absurd (.head _)))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.absurd (.head _)))))))))))))))))))

theorem stage_24 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 20) (imp (atom 20) bot)),
       (disj (atom 21) (imp (atom 21) bot)),
       (disj (atom 23) (imp (atom 23) bot))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 6] rfl

theorem stage_25 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 20) (imp (atom 20) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7] rfl

theorem stage_26 :
    valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head
    _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd
    (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))) (.both
    (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.absurd (.head _))))) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.absurd (.head _))))) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head
    _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.absurd (.head
    _))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use
    (.head _))))) (.use (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))))) (.absurd (.head _)))))))))) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.absurd (.head _))))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))))) (.absurd (.head _))))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))) (.use (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))))))))))) (.use (.head _)))))))))) (.use (.head
    _))))))))))))))))))) (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _)))))
    (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.absurd (.head _)))) (.absurd (.head _)))) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.intro_imp (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))) (.absurd (.head _)))) (.use (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))))))))))) (.use (.head _)))))))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))))))))))))

theorem stage_27 :
    valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (imp (imp (imp (atom 21) bot) bot) (atom 21)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head
    _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd
    (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))) (.both
    (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.nested (.head _) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.absurd (.head _))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.absurd (.head
    _))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head
    _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))))) (.absurd (.head _)))))))))) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.absurd (.head _)))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))))))))))) (.absurd (.head _))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))) (.use (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.tail _
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))) (.use (.head _)))))))))) (.use (.head
    _)))))))))))))))))) (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))) (.absurd (.head
    _)))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _)
    (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.absurd (.head _))))))))
    (.absurd (.head _)))) (.use (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.absurd (.head _))))) (.absurd (.head _)))) (.absurd (.head
    _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))) (.absurd (.head
    _)))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail _
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))))))))) (.absurd (.head _)))))))) (.absurd (.head _))))
    (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _)))))
    (.absurd (.head _)))) (.use (.head _))))))))) (.use (.head _)))))))))))))))))

theorem stage_28 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20)),
       (imp (imp (imp (atom 21) bot) bot) (atom 21)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 6] rfl

theorem stage_29 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (imp (imp (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom
      21) (atom 24)) (imp (atom 24) (atom 21)))) bot) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.nested (.head
    _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.head _) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.absurd (.head _))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd (.head _)))))))) (.nested (.head
    _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.absurd
    (.head _))))) (.absurd (.head _)))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd (.head _))))) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.absurd (.head _)))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))))))))))) (.absurd (.head _)))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.absurd
    (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.absurd (.head _)))) (.absurd (.head _)))) (.use (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.cases_on_or
    (.head _) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.absurd (.head _)))))))) (.absurd
    (.head _)))) (.use (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _)))))
    (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested (.head _) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd (.head _)))))))) (.absurd (.head
    _)))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack
    (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.absurd (.head _)))))))) (.absurd (.head _)))) (.absurd (.head _)))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))) (.absurd (.head _)))) (.use (.head
    _)))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail
    _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))))
    (.absurd (.head _)))))))) (.absurd (.head _)))) (.use (.head _)))))))))))))))))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (conj (conj (imp (atom 20) (atom 23)) (imp (atom 23) (atom 20))) (conj (imp (atom 21) (atom
      24)) (imp (atom 24) (atom 21)))) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (imp (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.head _) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _))))) (.unpack (.head _)
    (.use (.tail _ (.head _)))))) (.unpack (.head _) (.use (.tail _ (.head _)))))))))))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.absurd (.head _)))) (.use (.head _)))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _)
    (.use (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.absurd
    (.head _))))))))) (.use (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail _ (.head
    _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd (.head _))))))))) (.absurd (.head
    _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.absurd (.head _)))) (.use (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.absurd (.head _))))))))) (.use (.head _))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.tail _ (.head
    _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))))) (.absurd (.head
    _))))))))) (.use (.head _)))))))))))))))))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (imp (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) bot) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (conj (imp (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0)))) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
      0))) (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))))) :=
  (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.head _) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.absurd (.head _))))) (.unpack (.head _)
    (.use (.tail _ (.head _)))))) (.unpack (.head _) (.use (.tail _ (.head
    _))))))))))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))))))) (.use (.head _)))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.cases_on_or (.head
    _) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.absurd (.head _))))))))))))))))))))) (.intro_imp (.both
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.cases_on_or (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.head _))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head _))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))) (.absurd (.head _))))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))))))))))))))))))))

theorem stage_37 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_38 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 6) (imp (atom 6) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.head _))
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_39 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 21) (imp (atom 21) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use
    (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.absurd (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use
    (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _)))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_40 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 20) (imp (atom 20) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use
    (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.absurd (.head _)))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.head _)) (.use (.head
    _))))))))))))))))))))

theorem stage_41 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 20) (imp (atom 20) bot)),
       (disj (atom 21) (imp (atom 21) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step
    (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))
    (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))))))))

theorem stage_42 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 20) (imp (atom 20) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 21) (imp (atom 21) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0] rfl

theorem stage_44 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 20) bot) bot) (atom 20)),
       (imp (imp (imp (atom 21) bot) bot) (atom 21))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))))) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _)))))) (.use (.head _)))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))))) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))) (.use (.head
    _)))))))))))))))))

theorem stage_45 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 21) bot) bot) (atom 21)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0] rfl

theorem stage_47 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (imp (imp (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.use (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))) (.use (.head
    _))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))) (.use (.head
    _)))))))))))))))))

theorem stage_48 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (conj (imp (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0))) bot) (imp (conj (imp (atom 20) (atom 21)) (imp (atom
         21) (atom 20))) bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot) (conj (conj (imp (atom
         5) (atom 6)) (imp (atom 6) (atom 5))) (conj (imp (atom 20) (atom 21)) (imp (atom 21)
         (atom 20)))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_54 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5),
       (disj (atom 6) (imp (atom 6) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.head _))
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head
    _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_55 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5),
       (disj (atom 21) (imp (atom 21) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.absurd (.head _))))))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_56 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 20) (imp (atom 20) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_57 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5),
       (imp (imp (imp (atom 21) bot) bot) (atom 21))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))))) (.use (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.absurd (.head _)))))))))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_58 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem stage_59 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5)]
      (imp (imp (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))) (.absurd (.head _))))))) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.cases_on_or (.head
    _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))) (.use (.head _)))))))))))))))))

theorem stage_60 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_61 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_62 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))))))))))))

theorem stage_63 :
    ¬valid
      []
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_64 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (conj (imp (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0))) bot) (imp (conj (imp (atom 20) (atom 21)) (imp (atom
         21) (atom 20))) bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_65 :
    ¬valid
      [(conj (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot) (conj (conj (imp (atom
         5) (atom 6)) (imp (atom 6) (atom 5))) (conj (imp (atom 20) (atom 21)) (imp (atom 21)
         (atom 20)))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_66 :
    ¬valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_67 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_68 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_69 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_70 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_71 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_72 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_73 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_74 :
    ¬valid
      [(imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_75 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) bot),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_76 :
    ¬valid
      [(conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 20 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _))))))))))))))))

theorem menu_2 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6] rfl

theorem menu_3 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6] rfl

theorem menu_4 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6] rfl

theorem menu_5 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.cases_on_or
    (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.absurd (.head
    _))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))))))))))))

theorem menu_6 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7] rfl

theorem menu_7 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7] rfl

theorem menu_8 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7] rfl

theorem menu_9 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem menu_10 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem menu_11 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0] rfl

theorem menu_12 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7, 7] rfl

theorem menu_13 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7, 7] rfl

theorem menu_14 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7, 7] rfl

theorem menu_15 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21))))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 6, 0] rfl

theorem menu_16 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 6, 0] rfl

theorem menu_17 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 6, 0] rfl

theorem menu_18 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23)))]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7, 0] rfl

theorem menu_19 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (atom 5)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7, 0] rfl

theorem menu_20 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) bot),
       (conj (conj (imp (atom 20) (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))))
         (imp (disj (conj (atom 5) (atom 0)) (conj (imp (atom 5) bot) (atom 1))) (atom 20))) (conj
         (imp (atom 21) (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1)))) (imp
         (disj (conj (atom 6) (atom 0)) (conj (imp (atom 6) bot) (atom 1))) (atom 21)))),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (imp (atom 5) (atom 6)) (imp (atom 6) (atom 5))) bot)]
      (conj (imp (atom 20) (atom 21)) (imp (atom 21) (atom 20))) :=
  counter [7, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 7, 0] rfl

end Tests.Persistence.TwinEarth
