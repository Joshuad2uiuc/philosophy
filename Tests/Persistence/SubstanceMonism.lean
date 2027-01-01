module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SubstanceMonism (022)

A designated bearer has A and B and may have C. A distinct putative rival carries C alone.
Admissibility concerns combinations before any bearer is selected. A fourth label with no rival
claimant tests how far coverage extends.

 0  a  pair AC allowed
 1  b  pair BC allowed
 2  c  designated bearer has C
 7  h  fourth label individually admissible
12  m  designated profile maximal among admissible profiles
16  q  rival conceived
17  r  distinct rival present
19  t  triple ABC allowed
20  u  designated bearer has fourth label
25  z  fourth label can be added to designated profile
-/

namespace Tests.Persistence.SubstanceMonism

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25))]
      (imp (atom 17) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (atom 19) bot)]
      (imp (atom 17) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (atom 19) bot),
       (atom 7)]
      (imp (atom 17) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7)]
      (imp (atom 17) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_6 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2))]
      (conj (imp (atom 17) bot) (atom 20)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot)]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot)]
      (conj (imp (atom 17) bot) (atom 20)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot)]
      (conj (imp (atom 17) bot) (imp (atom 20) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _))))))))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))))))

theorem stage_10 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot)]
      (conj (imp (atom 17) bot) (imp (atom 16) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17))]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_12 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17))]
      (conj (imp (atom 17) bot) (imp (atom 16) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head _)) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))))))

theorem stage_13 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17))]
      (imp (atom 17) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17))]
      (conj (imp (atom 17) bot) (imp (atom 16) bot)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_16 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (conj (imp (atom 17) bot) (imp (atom 16) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head
    _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))))))))))))

theorem stage_17 :
    valid
      [(imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_18 :
    ¬valid
      [(imp (conj (atom 17) (atom 2)) bot)]
      (imp (atom 17) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (conj (atom 17) (atom 2)) bot),
       (conj (conj (atom 0) (atom 1)) (conj (conj (imp (atom 19) bot) (atom 12)) (atom 17)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_21 :
    valid
      [(imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 17) (atom 2))]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_22 :
    valid
      [(imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2)),
       (atom 17)]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))))))))

theorem stage_23 :
    valid
      [(imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 0) (atom 1)),
       (atom 12),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_24 :
    ¬valid
      [(imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot)]
      (imp (atom 17) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 12),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (conj (atom 0) (atom 1)) (conj (conj (imp (atom 19) bot) (atom 12)) (atom 17)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 17) (atom 2))]
      bot :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))

theorem stage_28 :
    valid
      [(imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 0) (atom 1)),
       (atom 12),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2)),
       (atom 17)]
      bot :=
  (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))

theorem stage_29 :
    valid
      [(imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_31 :
    valid
      [(imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 0) (atom 1)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2)),
       (atom 17)]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))))))))

theorem stage_32 :
    valid
      [(imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 19)) (atom 2)),
       (conj (atom 0) (atom 1)),
       (atom 12),
       (imp (conj (atom 0) (atom 1)) (atom 19))]
      (imp (atom 17) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))))))))))

theorem stage_33 :
    ¬valid
      [(imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 12),
       (imp (conj (atom 0) (atom 1)) (atom 19))]
      (imp (atom 17) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 19)) (atom 2)),
       (conj (conj (atom 0) (atom 1)) (conj (conj (imp (atom 19) bot) (atom 12)) (atom 17)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    valid
      [(imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 19)) (atom 2)),
       (conj (atom 17) (atom 2))]
      bot :=
  (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))

theorem stage_37 :
    valid
      [(imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 19)) (atom 2)),
       (conj (atom 0) (atom 1)),
       (atom 12),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 17)]
      bot :=
  (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))

theorem stage_38 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (atom 19) bot),
       (atom 7)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 19) (conj (atom 0) (atom 1))),
       (imp (atom 2) (atom 19)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (imp (conj (atom 17) (atom 2)) bot),
       (conj (imp (atom 25) (atom 7)) (imp (conj (atom 12) (atom 25)) (atom 20))),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (atom 7),
       (imp (conj (atom 12) (atom 19)) (atom 2)),
       (imp (atom 25) bot),
       (imp (atom 16) (atom 17)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (atom 17) (atom 2)) bot),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 0) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem menu_2 :
    valid
      [(imp (conj (atom 17) (atom 2)) bot),
       (conj (atom 17) (atom 2))]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem menu_3 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (conj (atom 12) (atom 19)) (atom 2))]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))))))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (conj (conj (atom 12) (atom 19)) (imp (atom 20) bot)) (atom 2)),
       (atom 12),
       (imp (conj (atom 17) (atom 2)) bot),
       (imp (atom 20) (atom 25)),
       (imp (conj (atom 0) (atom 1)) (atom 19)),
       (imp (atom 25) bot)]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _)))))))))))))))

end Tests.Persistence.SubstanceMonism
