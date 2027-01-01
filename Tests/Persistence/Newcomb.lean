module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Newcomb (069)

Two equally weighted players. A takes one box and B takes both. Both forecasts are accurate.
Compare switching each player at the table with replacing their policy before examination. One
prize exceeds two bonuses. Each intervention changes the selected act as stipulated.

 0  a  A's factual box full
 1  b  B's factual box full
17  r  exam observes replacement policy
19  t  tracking certificate in force for observed replacements, with strength set by the reading
       rule
20  u  A's box full after early switch to both
21  v  B's box full after early switch to one
23  x  A's box full after late switch to both
24  y  B's box full after late switch to one
-/

namespace Tests.Persistence.Newcomb

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 34 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21)))]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_2 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21)))]
      (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) bot)
      (imp (atom 1) bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.use (.head _)))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))))) (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21)))]
      (disj (conj (atom 0) (imp (atom 20) bot)) (conj (atom 21) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (atom 17)]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (atom 17)]
      (disj (conj (atom 0) (imp (atom 20) bot)) (conj (atom 21) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_7 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      (disj (conj (atom 0) (imp (atom 20) bot)) (conj (atom 21) (imp (atom 1) bot))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.unpack (.head _) (.take_left (.both (.use (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))))))))))))

theorem stage_8 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      (conj (conj (conj (imp (atom 20) bot) (atom 21)) (conj (imp (atom 23) (atom 0)) (imp (atom
      0) (atom 23)))) (conj (imp (atom 24) (atom 1)) (imp (atom 1) (atom 24)))) :=
  (.both (.both (.both (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.unpack (.head _) (.use (.tail _ (.head _)))))))) (.both (.intro_imp
    (.unpack (.tail _ (.head _)) (.use (.head _)))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.both
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.absurd (.head
    _)))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      (conj (conj (conj (imp (atom 20) bot) (atom 21)) (conj (imp (atom 23) (atom 0)) (imp (atom
      0) (atom 23)))) (conj (imp (atom 24) (atom 1)) (imp (atom 1) (atom 24)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_11 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      (conj (disj (conj (atom 0) (imp (atom 20) bot)) (conj (atom 21) (imp (atom 1) bot))) (conj
      (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
      (atom 1) (atom 24))))) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.cases_on_or (.head _) (.take_left (.both (.use (.tail _ (.tail _
    (.head _)))) (.use (.head _)))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.use (.tail _ (.head _))))

theorem stage_12 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19)]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19)]
      (conj (disj (conj (atom 0) (imp (atom 20) bot)) (conj (atom 21) (imp (atom 1) bot))) (conj
      (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
      (atom 1) (atom 24))))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21)))))]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21)))))]
      (conj (disj (conj (atom 0) (imp (atom 20) bot)) (conj (atom 21) (imp (atom 1) bot))) (conj
      (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
      (atom 1) (atom 24))))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0] rfl

theorem stage_16 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21)))))]
      (imp (imp (atom 17) bot) (conj (conj (atom 20) (imp (atom 21) bot)) (conj (atom 23) (imp
      (atom 24) bot)))) :=
  (.intro_imp (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))))) (.both
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))))))

theorem stage_17 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21)))))]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21)))))]
      (imp (imp (atom 17) bot) (conj (conj (atom 20) (imp (atom 21) bot)) (conj (atom 23) (imp
      (atom 24) bot)))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21))))),
       (imp (imp (atom 17) bot) (imp (atom 24) (atom 1)))]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_20 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21))))),
       (imp (imp (atom 17) bot) (imp (atom 24) (atom 1)))]
      (imp (imp (atom 17) bot) (conj (conj (atom 20) (imp (atom 21) bot)) (conj (atom 23) (imp
      (atom 24) bot)))) :=
  (.intro_imp (.both (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))))) (.both
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))))))))))

theorem stage_21 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (conj (atom 0) (imp (atom 1) bot))]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21)))]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot))]
      (disj (conj (atom 0) (imp (atom 23) bot)) (conj (atom 24) (imp (atom 1) bot))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (conj (conj (conj (imp (atom 20) bot) (atom 21)) (atom 23)) (imp (atom 24) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_25 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (conj (conj (atom 20) (imp (atom 21) bot)) (conj (atom 23) (imp (atom 24) bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (conj (atom 0) (imp (atom 1) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (conj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 17),
       (atom 19)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21)))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21)))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))),
       (imp (conj (atom 17) (atom 19)) (disj (imp (atom 20) bot) (atom 21))),
       (atom 19),
       (imp (imp (atom 17) bot) (conj (conj (imp (atom 20) (atom 0)) (imp (atom 0) (atom 20))) (conj (imp
         (atom 21) (atom 1)) (imp (atom 1) (atom 21))))),
       (imp (imp (atom 17) bot) (imp (atom 24) (atom 1)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

/- Assumption menu certificates · 0 -/
-- The menu search supplied no additional Lean certificates for this topic.

end Tests.Persistence.Newcomb
