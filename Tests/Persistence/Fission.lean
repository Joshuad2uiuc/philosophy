module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Fission (038)

Two histories begin with the same equal double transplant. L lives in both. Only R dies later in
B. Identity bits record the assessor’s verdict about L at surgery. The model does not settle
metaphysical identity.

 0  a  L is sole eligible candidate counted in A
 1  b  L is sole eligible candidate counted in B
 5  f  the original surgical roster is available for consultation
11  l  L merits concern at surgery
17  r  R merits concern at surgery
18  s  independent original tie breaker favors L
23  x  L judged identical in A
24  y  L judged identical in B
-/

namespace Tests.Persistence.Fission

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11)))),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail
    _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.absurd (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))

theorem stage_9 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11)))),
       (atom 5)]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.head _))) (.use (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))) (.use (.head _)))))) (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail
    _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.absurd (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11)))),
       (atom 5)]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) bot) (imp (atom 24) bot))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11)))),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.absurd (.head _)))))))))))

theorem stage_12 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11)))),
       (atom 5)]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) bot) (imp (atom 24) bot))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.head _))) (.use (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))) (.use (.head _)))))) (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))

theorem stage_13 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17)),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.absurd (.head _)))))))))))

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17)),
       (atom 5)]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) bot) (imp (atom 24) bot))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (imp (atom 17) (atom 11))),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.absurd (.head _)))))))))))

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (imp (atom 17) (atom 11))),
       (atom 5)]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) bot) (imp (atom 24) bot))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (imp (atom 17) (atom 11))),
       (atom 5),
       (imp (conj (atom 11) (imp (atom 18) bot)) (atom 17))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.absurd (.head _)))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (imp (atom 17) (atom 11))),
       (atom 5),
       (imp (conj (atom 11) (imp (atom 18) bot)) (atom 17))]
      (conj (conj (atom 11) (atom 17)) (conj (imp (atom 23) bot) (imp (atom 24) bot))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (imp (atom 17) (atom 11))),
       (atom 5),
       (imp (conj (atom 11) (imp (atom 18) bot)) (atom 17))]
      (conj (conj (atom 11) (imp (imp (atom 18) bot) (atom 17))) (conj (imp (atom 23) bot) (imp
      (atom 24) bot))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.use (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.intro_imp (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.use (.head _)))) (.use (.head _))))))) (.both (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.absurd (.head _)))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5),
       (conj (conj (conj (conj (atom 11) (atom 17)) (imp (atom 18) bot)) (imp (atom 23) bot)) (imp (atom
         24) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5),
       (conj (conj (conj (conj (imp (atom 18) bot) (imp (atom 0) bot)) (atom 1)) (imp (atom 23) bot))
         (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _)))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (disj (atom 11) (atom 17)),
       (atom 5),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24))))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.absurd (.head _)))))))))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (disj (atom 11) (atom 17)),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24))))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (disj (atom 11) (atom 17)),
       (atom 5),
       (conj (conj (conj (conj (atom 11) (atom 17)) (imp (atom 18) bot)) (imp (atom 23) bot)) (imp (atom
         24) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (disj (atom 11) (atom 17)),
       (atom 5),
       (conj (conj (conj (conj (imp (atom 18) bot) (imp (atom 0) bot)) (atom 1)) (imp (atom 23) bot))
         (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (disj (atom 11) (atom 17)),
       (atom 5),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24))))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.absurd (.head _)))))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (disj (atom 11) (atom 17)),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.absurd (.head _)))))))))))

theorem stage_35 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (conj (conj (conj (atom 11) (atom 17)) (imp (atom 18) bot)) (imp (atom 23) bot)) (imp (atom
         24) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (conj (conj (conj (imp (atom 18) bot) (imp (atom 0) bot)) (atom 1)) (imp (atom 23) bot))
         (atom 24))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (disj (atom 11) (atom 17)),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11)))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (conj (imp (atom 11) (atom 17)) (imp (atom 17) (atom 11)))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (disj (atom 11) (atom 17)),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (imp (atom 17) (atom 11))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (conj (disj (atom 11) (atom 17)) (imp (atom 17) (atom 11))),
       (atom 5),
       (imp (conj (atom 11) (imp (atom 18) bot)) (atom 17))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (atom 0)) (imp (atom 0) (atom 23))) (conj (imp (atom 24) (atom 1)) (imp
         (atom 1) (atom 24)))),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.absurd (.head _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.absurd (.head _)))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (atom 5),
       (conj (conj (conj (conj (imp (atom 18) bot) (imp (atom 0) bot)) (atom 1)) (imp (atom 23) bot))
         (atom 24))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _)))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 0) bot) (conj (imp (atom 1) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         1)))),
       (conj (conj (imp (atom 23) (disj (atom 0) (atom 18))) (imp (disj (atom 0) (atom 18)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 18))) (imp (disj (atom 1) (atom 18)) (atom
         24)))),
       (atom 5)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))) (.intro_imp (.unpack (.tail
    _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.absurd (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _)))))))))))))

end Tests.Persistence.Fission
