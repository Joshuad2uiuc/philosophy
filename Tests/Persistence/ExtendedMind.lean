module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ExtendedMind (075)

Otto, a trusted directory and a fast internal memory guide the same original trip to 53rd Street.
All immediately follow the first correction to 54th. The directory follows Otto after the second
correction. The endorsed internal benchmark counts as a prior belief. Belief variables always
concern the original address before correction.

 0  a  Otto follows second correction to 55th
 1  b  fast memory follows second correction
 3  d  directory entry originally endorsed
 4  e  Otto originally endorsed the entry
16  q  fast internal memory credited
17  r  profile includes second response
19  t  profile includes endorsement
23  x  Otto credited with original belief
24  y  directory user credited with original belief
-/

namespace Tests.Persistence.ExtendedMind

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 47 -/

theorem stage_1 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))))))))

theorem stage_2 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_3 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (atom 23) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (conj (atom 23) (imp (atom 24) bot)) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot)]
      (atom 23) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot)]
      (imp (atom 23) bot) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_7 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot)]
      (atom 23) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot)]
      (imp (atom 23) bot) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_9 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _)))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _)))))))))

theorem stage_10 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))))))))))))

theorem stage_11 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _)))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _)))))))))

theorem stage_12 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (conj (atom 23) (atom 24)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))))))))))))) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_13 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use
    (.head _))))))))))))

theorem stage_14 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (conj (atom 23) (atom 24)) :=
  counter [7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_15 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (atom 3),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use
    (.head _))))))))))))

theorem stage_16 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (atom 3),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (conj (atom 23) (atom 24)) :=
  (.both (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.use (.head _)))))))))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules
    (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_17 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (imp (atom 4) bot)),
       (atom 3),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 23) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_18 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (imp (atom 4) bot)),
       (atom 3),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (conj (atom 23) (atom 24)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    valid
      [(atom 16),
       (conj (atom 0) (imp (atom 4) bot)),
       (atom 3),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 24) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _))))))))))))

theorem stage_20 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (atom 23) :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)))))))))))

theorem stage_21 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23))))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (atom 23) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (conj (atom 17) (atom 19))) (conj (atom 23) (imp
         (atom 24) bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_24 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.use
    (.head _)))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.use (.head _)))))))))))))))

theorem stage_25 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_26 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19))]
      (atom 23) :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _)))))))))))

theorem stage_27 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24))))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19))]
      (atom 23) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (conj (atom 17) (atom 19))) (conj (atom 23) (imp
         (atom 24) bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_30 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.use (.head _)))))))))) (.two_rules (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.nested
    (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _)
    (.use (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.head _)) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))))))))))) (.two_rules (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.use (.head _)))))))))))))))))

theorem stage_31 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_32 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (atom 1)]
      (atom 23) :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _))))))))))))

theorem stage_33 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (atom 1)]
      (atom 23) :=
  counter [7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (atom 1)]
      bot :=
  counter [7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19))]
      (atom 23) :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.use (.head _)))))))))))

theorem stage_36 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (atom 23) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (conj (atom 17) (atom 19))) (conj (atom 23) (imp
         (atom 24) bot)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_38 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))))) (.two_rules (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail
    _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))) (.head _) (.absurd (.head _)))))))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.head _) (.use (.head
    _)))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head
    _) (.use (.head _))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))))) (.two_rules (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.use
    (.head _))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))) (.head _) (.use (.head _)))))))))))))))))))))

theorem stage_39 :
    ¬valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      bot :=
  counter [7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_45 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (atom 3) bot),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      bot :=
  counter [7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_46 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (atom 3),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      bot :=
  counter [7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_47 :
    ¬valid
      [(atom 16),
       (conj (atom 0) (imp (atom 4) bot)),
       (atom 3),
       (conj (atom 17) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 15 -/

theorem menu_1 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.use (.head _))))))))))))

theorem menu_2 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.use
    (.head _)))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.use (.head _)))))))))))))))

theorem menu_3 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23))))]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))))))))

theorem menu_4 :
    valid
      [(atom 16),
       (imp (atom 1) bot),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.use (.head _))))))

theorem menu_5 :
    valid
      [(conj (atom 0) (atom 4)),
       (imp (atom 1) bot),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.use (.head _))))))

theorem menu_6 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.two_rules (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _)))))))))))))))))

theorem menu_7 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (atom 3),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))))))))))))

theorem menu_8 :
    valid
      [(atom 3),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.curry_rule (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.use (.head
    _)))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.head _)) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.use
    (.head _))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.head _) (.use (.head
    _))))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.nested
    (.tail _ (.head _)) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))))))))) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.head _) (.use (.head _))))))))))))))))))))

theorem menu_9 :
    valid
      [(atom 16),
       (conj (atom 0) (atom 4)),
       (atom 3),
       (conj (imp (atom 17) bot) (atom 19)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23))))]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _)))))))))))))))))

theorem menu_10 :
    valid
      [(atom 3),
       (imp (atom 1) bot),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.use (.head _))))))

theorem menu_11 :
    valid
      [(imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (atom 1) bot),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.use (.head _))))))

theorem menu_12 :
    valid
      [(imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (imp (atom 1) bot),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.use (.head _))))))

theorem menu_13 :
    valid
      [(atom 16),
       (conj (atom 0) (imp (atom 4) bot)),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 3))) (conj (imp (atom 24) (atom 16)) (imp (atom 16) (atom
         24)))),
       (imp (disj (imp (atom 19) bot) (conj (imp (atom 4) (atom 3)) (imp (atom 3) (atom 4)))) (conj (imp
         (atom 23) (atom 24)) (imp (atom 24) (atom 23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.two_rules (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _)))))))))))))))))

theorem menu_14 :
    valid
      [(conj (atom 0) (imp (atom 4) bot)),
       (conj (conj (conj (atom 0) (atom 1)) (conj (atom 4) (atom 16))) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _)))))))

theorem menu_15 :
    valid
      [(atom 16),
       (conj (atom 0) (imp (atom 4) bot)),
       (conj (atom 17) (imp (atom 19) bot)),
       (imp (conj (disj (imp (atom 17) bot) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))) (disj
         (imp (atom 19) bot) (atom 4))) (conj (imp (atom 23) (atom 16)) (imp (atom 16) (atom
         23)))),
       (atom 1)]
      (atom 23) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.nested (.head _) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use
    (.head _)))))))))))))

end Tests.Persistence.ExtendedMind
