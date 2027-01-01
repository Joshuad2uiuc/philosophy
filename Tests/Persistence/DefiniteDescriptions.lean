module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · DefiniteDescriptions (033)

Two tables are visible. Speaker and listener each select one privately. Their answers are total
for their own singleton restrictions. A public pointing cue is a proposed means of coordinating
them.

 0  a  left table covered
 1  b  right table covered
 7  h  listener sees cue
11  l  listener picks left
15  p  cue indicates left
16  q  listener follows the cue when seen
18  s  speaker picks left
23  x  speaker affirms covered
24  y  listener affirms covered
-/

namespace Tests.Persistence.DefiniteDescriptions

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_6 :
    valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_7 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) (imp (atom 1) bot)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_8 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_9 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) (imp (atom 1) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))

theorem stage_10 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_11 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) (imp (atom 1) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))

theorem stage_12 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.tail _ (.head _)) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))))))

theorem stage_13 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) (imp (atom 1) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.tail _ (.head _)) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))))

theorem stage_14 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.tail _ (.head _)) (.absurd (.head
    _))))))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.cases_on_or (.head _) (.unpack
    (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _ (.head _)) (.absurd (.head
    _)))))))))))))))))

theorem stage_15 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) (imp (atom 1) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.tail _ (.head _))
    (.absurd (.head _))))))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.cases_on_or (.head _)
    (.unpack (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _ (.head _)) (.absurd
    (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.use (.head _))))))

theorem stage_16 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) (atom 23)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      (conj (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) (atom 23)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _)
    (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack
    (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (conj (atom 23) (atom 24)) (imp (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18)))
         bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (conj (atom 7) (atom 16)) (conj (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18)))
         (imp (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) bot)))]
      bot :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _)
    (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.head _)) (.absurd (.head _)))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.head _))
    (.absurd (.head _)))))))))))))))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (conj (atom 23) (atom 24)) (imp (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18)))
         bot))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (conj (atom 7) (atom 16)) (conj (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18)))
         (imp (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) bot)))]
      bot :=
  (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (atom 7),
       (atom 16)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))) (.intro_imp (.curry_rule (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.use (.head _)))))))))))

theorem stage_33 :
    ¬valid
      [(imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (atom 7),
       (atom 16)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (conj (atom 23) (atom 24)) (imp (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18)))
         bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_36 :
    valid
      [(imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (conj (atom 7) (atom 16)) (conj (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18)))
         (imp (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) bot)))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))) (.use (.head _)))))))))))))

theorem stage_37 :
    ¬valid
      [(imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (atom 7),
       (atom 16)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (atom 23) (atom 24)),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))),
       (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18))),
       (imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (atom 7),
       (atom 16)]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _)))))))))))

theorem menu_2 :
    valid
      [(imp (conj (atom 7) (atom 16)) (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))),
       (conj (conj (atom 7) (atom 16)) (conj (conj (imp (atom 18) (atom 15)) (imp (atom 15) (atom 18)))
         (imp (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) bot)))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))) (.use (.head _)))))))))))))

theorem menu_3 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))))))))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1)))) (imp
         (disj (conj (atom 18) (atom 0)) (conj (imp (atom 18) bot) (atom 1))) (atom 23))),
       (conj (imp (atom 24) (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1)))) (imp
         (disj (conj (atom 11) (atom 0)) (conj (imp (atom 11) bot) (atom 1))) (atom 24))),
       (conj (atom 23) (atom 24))]
      (conj (imp (atom 18) (atom 11)) (imp (atom 11) (atom 18))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.tail _ (.head _)) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.cases_on_or (.head _) (.unpack (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))))))

end Tests.Persistence.DefiniteDescriptions
