module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Inquiry (041)

A straight teacher answers truthfully and an inverted teacher reverses both replies. A known true
reference question anchors the code. A row tests one plan on one binary target, leaving
understanding and recollection open.

 0  a  initial reference reply yes
 2  c  current code straight
 3  d  learner returns yes
12  m  repeat simultaneous with target
14  o  old code straight
17  r  repeated reference reply yes
18  s  target reply yes
19  t  target true
-/

namespace Tests.Persistence.Inquiry

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 113 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.absurd (.head _))))))))))))

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_4 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))) (.nested
    (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))))))) (.use
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.use
    (.head _))))))))))))))

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_6 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3)))]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _))))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))) (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.use (.head _)))) (.use (.head _))))) (.absurd (.head _))))))))) (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)))))))) (.absurd (.head _))))))) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.use (.head _))))))))))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (imp (atom 12) bot) (conj (imp (atom 17) (atom 0)) (imp (atom 0) (atom 17))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (imp (imp (atom 12) bot) (conj (imp (atom 17) (atom 0)) (imp (atom 0) (atom 17))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_12 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.use (.head _))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd
    (.head _)))))))))))

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.head
    _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.use (.head _))))))) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_16 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _))))))))) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))) (.nested (.tail _ (.tail _ (.head
    _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)))) (.use
    (.head _))))) (.absurd (.head _))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.nested (.head _) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _))))))) (.absurd (.head _))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))) (.nested (.tail _
    (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.use (.head _)))))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (atom 18) (atom
      19)) (imp (atom 19) (atom 18)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))))]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (atom 18) (atom
      19)) (imp (atom 19) (atom 18)))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _)))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.absurd (.head _))))))))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _))))))))))) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _))))) (.use (.head _))))))))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.tail
    _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _)))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _)))) (.use (.head _))))) (.absurd (.head _))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))) (.absurd (.head _))))))) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd
    (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _
    (.tail _ (.head _))))) (.use (.head _))))) (.use (.head _))))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_28 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 19) (imp (atom 19) bot))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.use (.head _)))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _)))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _)))))))))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.use (.head _))))))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))) (.use (.head _)))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.use (.head _)))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))) (.use (.head _)))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.absurd (.head _))))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _))))))))))))))) (.use
    (.head _)))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head
    _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _)))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.use (.head _)))))))))))))) (.use (.head _)))))))))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.use (.head _))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.use (.head _))))))) (.unpack (.head
    _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail
    _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.use (.head _)))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))) (.use (.head
    _))))))))))))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (imp (imp (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3)
      (atom 19)) (imp (atom 19) (atom 3)))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _)
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.use (.head _))))))))))))))))))))) (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail
    _ (.head _))))) (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))) (.use (.head _)))) (.unpack
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.both (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))) (.nested (.tail _ (.head _))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _)))))))))))))))))))) (.intro_imp (.curry_rule (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.use (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))) (.use (.head
    _))))))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.absurd (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.absurd (.head _)))))))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))))) (.use (.head _))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.absurd (.head _)))))))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_38 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.nested (.head _) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.use (.head _)))) (.use (.head _))))) (.absurd (.head _))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))) (.absurd (.head _))))))) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd
    (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _
    (.tail _ (.head _))))) (.use (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _)))))))))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_40 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 19) (imp (atom 19) bot))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _))))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.absurd (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _)))))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.absurd (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.absurd (.head _))))))))))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_42 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))) (.nested
    (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head
    _))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.absurd (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.use (.head _))))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.use
    (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.absurd (.head
    _))))))))))))))

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3) (atom 19))
      (imp (atom 19) (atom 3)))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_44 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (imp (imp (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 3)
      (atom 19)) (imp (atom 19) (atom 3)))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.use (.head _))))))))))))))))))))) (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))))))) (.nested (.tail _ (.tail _ (.tail _ (.head
    _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.nested (.tail
    _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)))))))))))

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (conj (imp (atom
      14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom
      0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 14)
      (atom 2)) (imp (atom 2) (atom 14)))))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_46 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (conj (imp (atom
      14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom
      0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 14)
      (atom 2)) (imp (atom 2) (atom 14)))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))) (.nested
    (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.absurd (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.absurd (.head _))))))))))) (.both (.intro_imp (.both (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail
    _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.absurd (.head _)))))))))) (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.absurd (.head _)))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.absurd (.head _))))))))))))

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (conj (imp (atom
      14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom
      0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 14)
      (atom 2)) (imp (atom 2) (atom 14)))))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_48 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (conj (imp (atom
      14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom
      0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 14)
      (atom 2)) (imp (atom 2) (atom 14)))))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _)))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))) (.use (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.absurd (.head _))))))))))) (.both (.intro_imp
    (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.absurd (.head _)))))))))) (.intro_imp (.both (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail
    _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.absurd (.head
    _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.absurd (.head
    _))))))))))))

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (conj (imp (atom
      14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom
      0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 14)
      (atom 2)) (imp (atom 2) (atom 14)))))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_50 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (imp (imp (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (conj
      (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp (atom
      17) (atom 0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp
      (atom 14) (atom 2)) (imp (atom 2) (atom 14)))))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head
    _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))
    (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.use
    (.head _)))))))) (.nested (.head _) (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _)
    (.use (.head _)))))))) (.absurd (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _)))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _))))))) (.curry_rule (.head _) (.nested (.head _)
    (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))))) (.nested (.head _)
    (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.absurd (.head
    _))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.head _) (.nested (.head _) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.head _) (.use (.head _))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))))
    (.nested (.head _) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head _))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))) (.head _) (.use (.head
    _))))))))))) (.absurd (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _)))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.both (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.use (.head _))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.nested (.head _)
    (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head _) (.use (.head
    _))))))))))) (.absurd (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.unpack (.tail
    _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))) (.nested (.head _)
    (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))) (.use (.head
    _))))))))))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head _)))))))))))))

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp (conj (imp (atom
      14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom
      0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 14)
      (atom 2)) (imp (atom 2) (atom 14)))))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (imp (atom 12) (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp
      (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp
      (atom 17) (atom 0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj
      (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))))))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_54 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (disj (atom 19) (imp (atom 19) bot))]
      (imp (atom 12) (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp
      (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp
      (atom 17) (atom 0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj
      (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))))))) :=
  (.intro_imp (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.nested (.head
    _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _
    (.head _))))) (.use (.head _))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.absurd (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.absurd (.head
    _))))))))))) (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.absurd (.head _)))))))))) (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.absurd (.head _)))))))))))))

theorem stage_55 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (imp (atom 12) (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp
      (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp
      (atom 17) (atom 0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj
      (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))))))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_56 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (imp (atom 12) (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp
      (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp
      (atom 17) (atom 0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj
      (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))))))) :=
  (.intro_imp (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.use (.head _))))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.absurd (.head _))))))))))) (.both (.intro_imp (.both
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.absurd (.head
    _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd (.head _))))))))))
    (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd
    (.head _)))))))))))))

theorem stage_57 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (imp (atom 12) (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) (conj (imp
      (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0) (atom 17)) (imp
      (atom 17) (atom 0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj
      (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))))))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_58 :
    valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (imp (imp (imp (atom 12) (conj (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3)))
      (conj (imp (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))) (conj (imp (atom 0)
      (atom 17)) (imp (atom 17) (atom 0)))) (imp (conj (imp (atom 0) (atom 17)) (imp (atom 17)
      (atom 0))) (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))))))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.intro_imp (.both (.both (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.head _) (.nested (.head
    _) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _)
    (.use (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))
    (.head _) (.use (.head _))))))))) (.nested (.head _) (.intro_imp (.both (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))) (.head _) (.unpack (.tail _ (.tail
    _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _) (.use (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))))) (.head _)
    (.use (.head _))))))))))) (.absurd (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))) (.nested (.tail _ (.head _))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.head _) (.nested (.head _)
    (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head _))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.nested (.head _)
    (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))))) (.head _)
    (.use (.head _))))))))))) (.absurd (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))))))))))))))) (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail
    _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.unpack
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.head _) (.nested (.head _) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head
    _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.nested (.head
    _) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))))) (.absurd (.head
    _)))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))))) (.both (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _)
    (.use (.head _))))))))) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _)
    (.use (.head _)))))))))))) (.use (.head _)))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.intro_imp (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.absurd (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.head _)) (.absurd (.head _))))) (.both (.intro_imp (.both (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _)))
    (.absurd (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.head _))) (.absurd (.head _)))))) (.intro_imp (.both (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.absurd
    (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.head _))) (.absurd (.head _))))))))) (.use (.head _)))))))))))

theorem stage_59 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_60 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.both (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.use (.head _)))))))))))) (.nested (.tail _ (.tail _ (.head
    _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.head _))
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))
    (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.absurd
    (.head _)))))))))))))

theorem stage_61 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_62 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use
    (.head _))))))))))))))) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.intro_imp (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.use (.head _)))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.use (.head _)))))))))))))))

theorem stage_63 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_64 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))))))))))))))) (.nested (.tail
    _ (.tail _ (.head _))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.nested (.head _) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)))))))))))) (.absurd (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.nested (.head _) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)))))))))))) (.absurd (.head
    _)))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head
    _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.use (.head _)))) (.use (.head _))))) (.absurd (.head _)))))))))) (.nested (.tail
    _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.use (.tail _
    (.tail _ (.head _))))) (.use (.head _))))))))) (.use (.head _)))) (.use (.head
    _)))))))))))))))

theorem stage_65 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_66 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0] rfl

theorem stage_67 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (conj (conj (conj (conj (conj (atom 14) (imp (atom 2) bot)) (atom 0)) (atom 17)) (imp (atom
         12) bot)) (atom 19)) (imp (atom 18) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_68 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (conj (conj (conj (conj (atom 12) (imp (atom 2) bot)) (imp (atom 17) bot)) (atom 19)) (imp
         (atom 18) bot)) (imp (atom 3) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.absurd (.head _))))) (.nested (.head _) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.head _)) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _)))))))))))

theorem stage_69 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0] rfl

theorem stage_70 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_71 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.use (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _)))))))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))))))))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail
    _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.use (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.use (.head _)))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested
    (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.use
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.absurd (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head
    _))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.use (.head _))))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd (.head _)))))))))))))))

theorem stage_72 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_73 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use
    (.head _))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))))) (.nested
    (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.use (.head _))))))))))))) (.use (.head _))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _)
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _)))))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))))) (.use (.head _))))))) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack (.head
    _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head
    _))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.use (.head _))))))) (.use (.head _)))))))))))))))))

theorem stage_74 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_75 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.use (.head
    _)))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.use (.head _))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.nested (.head
    _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))
    (.absurd (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.nested (.head
    _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))
    (.absurd (.head _)))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)))) (.use (.head
    _))))) (.absurd (.head _)))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.use (.head _)))) (.use (.head
    _))))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _))
    (.use (.head _))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.use (.head _))))))))))) (.absurd (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.use (.head _))))))))))) (.absurd (.head _)))))))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.use (.head _)))) (.use (.head _))))) (.absurd (.head _))))))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head
    _)))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))) (.use (.head _)))) (.use (.head _)))))))))))))))))

theorem stage_76 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_77 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_78 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (conj (conj (conj (conj (conj (atom 14) (imp (atom 2) bot)) (atom 0)) (atom 17)) (imp (atom
         12) bot)) (atom 19)) (imp (atom 18) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_79 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (conj (conj (conj (conj (atom 12) (imp (atom 2) bot)) (imp (atom 17) bot)) (atom 19)) (imp
         (atom 18) bot)) (imp (atom 3) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.head _)
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd (.head _))))) (.nested
    (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.absurd (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.use (.head _)))))))))))

theorem stage_80 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0] rfl

theorem stage_81 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_82 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.use (.head _))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _
    (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.use (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.absurd (.head _)))))))))))

theorem stage_83 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_84 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.nested (.head
    _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.use (.head _))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.head _)) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_85 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_86 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested
    (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.use (.head _))))))) (.absurd (.head _)))))))) (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _)))) (.use (.head _))))) (.absurd (.head _)))))) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.use (.head _)))) (.use
    (.head _)))))))))))))

theorem stage_87 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_88 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_89 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (conj (conj (conj (conj (conj (atom 14) (imp (atom 2) bot)) (atom 0)) (atom 17)) (imp (atom
         12) bot)) (atom 19)) (imp (atom 18) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_90 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (conj (conj (conj (conj (atom 12) (imp (atom 2) bot)) (imp (atom 17) bot)) (atom 19)) (imp
         (atom 18) bot)) (imp (atom 3) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.absurd (.head _)))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.use (.head _)))))))))))

theorem stage_91 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_92 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_93 :
    valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.curry_rule (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.use (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))))))) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))))))))))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail
    _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.use (.head _))))))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))))))))))))))))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.use (.head _)))))))))))) (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.absurd (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use
    (.head _))))))))))) (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _
    (.tail _ (.head _))))) (.use (.head _))))))) (.use (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd (.head
    _)))))))))))))))

theorem stage_94 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 14) (imp (atom 14) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_95 :
    valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.curry_rule (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _)))))))))))))))
    (.use (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))))) (.nested
    (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.use (.head _))))))))))))) (.use (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.both
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _)))))))))))) (.nested (.head _)
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp
    (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))) (.use (.head _))))))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use
    (.head _))))))))))) (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use (.tail _
    (.tail _ (.head _))))) (.use (.head _))))))) (.use (.head _)))))))))))))))))

theorem stage_96 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 14) bot) bot) (atom 14)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_97 :
    valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      (imp (imp (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))) (.nested
    (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.use (.head _))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.intro_imp (.both (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested (.tail _
    (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _)))) (.use (.head _))))) (.absurd (.head _))))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.both (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _)))))))))))) (.absurd (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.head _)) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _)))))))))))) (.absurd (.head _))))))))) (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))) (.nested (.tail _
    (.tail _ (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head
    _))))) (.use (.head _))))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.head _) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.use (.head _))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.both (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.tail _ (.tail _ (.head _)))))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _)))) (.use (.head
    _))))) (.absurd (.head _)))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _))
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))))))))
    (.absurd (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.nested (.head _)
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _))))))))))) (.absurd (.head
    _))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))) (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _)))))
    (.use (.head _)))))))))))))))))

theorem stage_98 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_99 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_100 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (conj (conj (conj (conj (conj (atom 14) (imp (atom 2) bot)) (atom 0)) (atom 17)) (imp (atom
         12) bot)) (atom 19)) (imp (atom 18) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_101 :
    valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (conj (conj (conj (conj (atom 12) (imp (atom 2) bot)) (imp (atom 17) bot)) (atom 19)) (imp
         (atom 18) bot)) (imp (atom 3) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp
    (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd (.head _))))) (.nested (.tail
    _ (.head _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.absurd (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))))))

theorem stage_102 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0] rfl

theorem stage_103 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_104 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3)))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_105 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (imp (atom 12) bot) (conj (imp (atom 17) (atom 0)) (imp (atom 0) (atom 17))))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_106 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (imp (imp (atom 12) bot) (conj (imp (atom 17) (atom 0)) (imp (atom 0) (atom 17))))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_107 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_108 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_109 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_110 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_111 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_112 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_113 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 40 -/

theorem menu_1 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_2 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (conj (conj (conj (conj (atom 12) (imp (atom 2) bot)) (imp (atom 17) bot)) (atom 19)) (imp
         (atom 18) bot)) (imp (atom 3) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.absurd (.head _)))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.use (.head _)))))))))))

theorem menu_3 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_4 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_5 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_6 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_7 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_8 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_9 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_10 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_11 :
    ¬valid
      [(conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_12 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_13 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_14 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_15 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_16 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_17 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_18 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (imp (atom 12) bot) (conj (imp (atom 17) (atom 0)) (imp (atom 0) (atom 17))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_19 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (imp (atom 12) bot) (conj (imp (atom 17) (atom 0)) (imp (atom 0) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_20 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_21 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_22 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_23 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_24 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_25 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_26 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_27 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 0)) (imp (atom 0) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 0)) (imp (atom 0) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_28 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_29 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (conj (conj (conj (conj (atom 12) (imp (atom 2) bot)) (imp (atom 17) bot)) (atom 19)) (imp
         (atom 18) bot)) (imp (atom 3) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.absurd (.head _))))) (.nested (.head _) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.head _)) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _)))))))))))

theorem menu_30 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_31 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_32 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_33 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_34 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0) (atom 17))
         (atom 18)))) (imp (conj (imp (atom 18) (conj (atom 0) (atom 17))) (imp (conj (atom 0)
         (atom 17)) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_35 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_36 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_37 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17)))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_38 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (imp (atom 12) (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 17)
         (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_39 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17)))))]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_40 :
    ¬valid
      [(conj (imp (atom 0) (atom 14)) (imp (atom 14) (atom 0))),
       (conj (imp (atom 18) (conj (imp (atom 2) (atom 19)) (imp (atom 19) (atom 2)))) (imp (conj (imp
         (atom 2) (atom 19)) (imp (atom 19) (atom 2))) (atom 18))),
       (conj (imp (atom 14) (atom 2)) (imp (atom 2) (atom 14))),
       (conj (imp (atom 3) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 3))),
       (disj (conj (imp (atom 17) (atom 2)) (imp (atom 2) (atom 17))) (conj (imp (atom 12) bot) (conj
         (imp (atom 17) (atom 14)) (imp (atom 14) (atom 17))))),
       (atom 12)]
      (conj (imp (atom 3) (atom 19)) (imp (atom 19) (atom 3))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6] rfl

end Tests.Persistence.Inquiry
