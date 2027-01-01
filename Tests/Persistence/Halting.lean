module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Halting (057)

Each of two programs inverts a definite prediction on its own code. Both return a bit on a common
third input. Rows specify behavior, without a compiler or a proof of realizability in the register
language.

 0  a  tester answers on self-query A
 1  b  tester answers on self-query B
 2  c  A prediction is halt if answered
 3  d  B prediction is halt if answered
 4  e  A halts on itself
 5  f  B halts on itself
 6  g  tester explicitly abstains on A
 7  h  tester explicitly abstains on B
 8  i  A returns one on control
 9  j  B returns one on control
-/

namespace Tests.Persistence.Halting

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot)))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (imp (conj (imp (atom 8) (atom 9)) (imp
      (atom 9) (atom 8))) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (imp (conj (imp (atom 8) (atom 9)) (imp
      (atom 9) (atom 8))) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_6 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9)]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (imp (conj (imp (atom 8) (atom 9)) (imp
      (atom 9) (atom 8))) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))))))))))))))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use
    (.head _)))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9)]
      (conj (imp (atom 4) bot) (imp (atom 5) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5)))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5)))]
      (conj (imp (atom 4) bot) (imp (atom 5) bot)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 6) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 6) bot)]
      (conj (imp (atom 4) bot) (imp (atom 5) bot)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 7] rfl

theorem stage_12 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_13 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot)]
      (conj (imp (atom 4) bot) (imp (atom 5) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.use (.head _))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _)))))))))

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot)]
      (conj (imp (atom 6) bot) (imp (atom 7) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_15 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_16 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (imp (atom 6) bot) (imp (atom 7) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.use (.head _)))))) (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

theorem stage_17 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 4) bot) (imp (atom 5)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))))))))))))))) (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.nested
    (.tail _ (.head _)) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 4) bot) (imp (atom 5)
      bot))) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 4) bot) (imp (atom 5)
      bot))) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_23 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 4) bot) (imp (atom 5)
      bot))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))))))))
    (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.use (.head _))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.cases_on_or (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _)))))))))))

theorem stage_24 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3)))))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))))))

theorem stage_25 :
    ¬valid
      []
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 8) bot) (atom 9)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (disj (atom 0) (atom 1))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _)))))))))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3)))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 8) bot) (atom 9)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (disj (atom 0) (atom 1))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.head _)) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot)))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(atom 9)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (conj (imp (atom 8) bot) (atom 9)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (disj (atom 0) (atom 1))]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 6) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (imp (atom 8) bot),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (conj (imp (conj (atom 0) (atom 6)) bot) (imp (conj (atom 1) (atom 7)) bot)),
       (conj (imp (imp (disj (atom 0) (atom 6)) bot) (imp (atom 4) bot)) (imp (imp (disj (atom 1) (atom
         7)) bot) (imp (atom 5) bot))),
       (atom 9),
       (conj (imp (atom 6) (imp (atom 4) bot)) (imp (atom 7) (atom 5))),
       (imp (atom 7) bot),
       (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 2 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (atom 1) (conj
         (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3)))))]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 0) (conj (imp (atom 4) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 4))))
         (imp (atom 1) (conj (imp (atom 5) (imp (atom 3) bot)) (imp (imp (atom 3) bot) (atom
         5))))),
       (conj (imp (atom 0) (conj (imp (atom 2) (atom 4)) (imp (atom 4) (atom 2)))) (imp (conj (atom 1)
         (atom 9)) (conj (imp (atom 3) (atom 5)) (imp (atom 5) (atom 3))))),
       (atom 9)]
      (conj (imp (atom 0) bot) (imp (atom 1) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.use (.head _))))))))))))))))

end Tests.Persistence.Halting
