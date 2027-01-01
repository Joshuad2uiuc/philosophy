module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SocialChoice (009)

Two voters. F has wholly flat ballots. At Z both rank z above x tied with y. At S the first ties x
with y and the second favors x. Compare only x against y and test three social comparisons,
without classifying full rules.

 0  a  society favors x at F
 1  b  society favors y at F
 2  c  society favors x at Z
 3  d  society favors y at Z
 4  e  society favors x at S
 5  f  society favors y at S
17  r  default strictly ranks x over y rather than y over x
19  t  exception suspends default at F
-/

namespace Tests.Persistence.SocialChoice

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 47 -/

theorem stage_1 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_4 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_5 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19)]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3))
      (imp (atom 3) (atom 1)))) :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (imp (atom 19) bot)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (imp (atom 19) bot)]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3))
      (imp (atom 3) (atom 1)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head _))))))))))))) (.both (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.absurd (.head _))))))))))))

theorem stage_8 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (imp (atom 19) bot)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_11 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.use (.head _)))))))))))) (.both (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.head _)) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.use (.head _))))))))))))

theorem stage_12 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (atom 4)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.head _)) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))))))))))) (.use
    (.tail _ (.tail _ (.head _)))))

theorem stage_13 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _)))))))))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.head _)) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))

theorem stage_14 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (atom 4)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_15 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head _))))))))))))))) (.both
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.use (.head _)))))))))))))))

theorem stage_16 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))]
      (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (atom 4)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_17 :
    valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head
    _)))))))))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head
    _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _))))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [7, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
         bot))) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 3))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    valid
      [(atom 4),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.use (.head
    _))))))))))))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head
    _)))))))))))))))

theorem stage_24 :
    ¬valid
      [(atom 4),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [7, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(atom 4),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
         bot))) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7] rfl

theorem stage_27 :
    valid
      [(atom 4),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 3))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_28 :
    ¬valid
      [(atom 4),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head
    _)))))))))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.use (.head _))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_32 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (atom 4),
       (atom 19)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _)))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _)))))))))))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use
    (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))))))))))

theorem stage_33 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(atom 4),
       (atom 19)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
         bot))) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 3))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))))

theorem stage_37 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (atom 4),
       (atom 19)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4)]
      bot :=
  counter [0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17)]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19)]
      bot :=
  counter [0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 4),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (atom 4) (atom 5)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (imp (atom 3)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))))))))) (.both
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.head _)) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use
    (.head _))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (atom 3))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.use (.head _)))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.use (.head _)))))))))))))))

theorem menu_4 :
    valid
      [(conj (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))) (conj (imp (atom 3) (imp (atom 17)
         bot)) (imp (imp (atom 17) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (conj (atom 17) (imp (atom 19) bot))) (imp (conj (atom 17) (imp (atom
         19) bot)) (atom 0))) (conj (imp (atom 1) (conj (imp (atom 17) bot) (imp (atom 19) bot)))
         (imp (conj (imp (atom 17) bot) (imp (atom 19) bot)) (atom 1)))),
       (atom 17),
       (atom 19),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.use (.head _))))))))))))

end Tests.Persistence.SocialChoice
