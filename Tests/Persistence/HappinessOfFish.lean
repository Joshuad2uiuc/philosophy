module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · HappinessOfFish (099)

Actual fish swim easily in swift water and feel joy. A joyless swift lookalike is always live for
Zhuangzi. Huizi may also consider calm scenes with joy, paired with either rule for calm
exceptions.

 2  c  Huizi allows a calm joyful scene
10  k  Huizi knows Zhuangzi lacks knowledge of felt joy here
12  m  Huizi allows calm with the exception excluded
13  n  Huizi allows calm with the exception admitted
19  t  Huizi considers a version of Zhuangzi who allows the exception
23  x  Zhuangzi actually admits an unhappy calm swimmer
25  z  Huizi considers a version of Zhuangzi who rules out the calm exception
-/

namespace Tests.Persistence.HappinessOfFish

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 58 -/

theorem stage_1 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.use (.head
    _))))))))))))

theorem stage_2 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 23)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.use (.head
    _))))))))))))

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (atom 23)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (atom 23),
       (atom 25)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 23),
       (atom 25)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_6 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 23),
       (atom 25)]
      (conj (imp (atom 10) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 10))) :=
  (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _))))) (.use (.head _))))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 23),
       (atom 25)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 23),
       (atom 25)]
      (conj (imp (atom 10) (imp (atom 2) bot)) (imp (imp (atom 2) bot) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 23),
       (atom 25)]
      (imp (imp (atom 2) bot) (atom 10)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 23)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 23)]
      (imp (imp (atom 2) bot) (atom 10)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot)]
      (imp (imp (atom 2) bot) (atom 10)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_15 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2)]
      (imp (imp (atom 2) bot) (atom 10)) :=
  (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.absurd (.head _))))

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2)]
      (imp (atom 10) bot) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.absurd (.head _)))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.absurd (.head _)))))

theorem stage_18 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (imp (atom 19) bot)]
      (imp (atom 10) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.head _)) (.step (.tail _
    (.head _)) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (atom 19)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (atom 19)]
      (imp (atom 10) bot) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (atom 19),
       (imp (conj (atom 2) (atom 25)) (atom 12))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head
    _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.absurd (.head _)))))

theorem stage_22 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (atom 19),
       (imp (conj (atom 2) (atom 25)) (atom 12))]
      (imp (atom 10) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))

theorem stage_23 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _)))))) (.use (.head _))))))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10)))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (atom 23) (atom 12)) (imp (atom 10) bot))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))))))))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))) (.use (.head _))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (conj (conj (atom 23) (atom 12)) (imp (atom 10) bot))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_35 :
    valid
      [(atom 19),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use
    (.head _)))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _))))))) (.use (.head _)))))))))))))

theorem stage_36 :
    ¬valid
      [(atom 19)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(atom 19),
       (conj (conj (atom 23) (atom 12)) (imp (atom 10) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_39 :
    valid
      [(atom 19),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_40 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_41 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.absurd (.head _)))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.absurd (.head _)))))))

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(atom 2),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (conj (atom 23) (atom 12)) (imp (atom 10) bot))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_45 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (imp (atom 19) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 23)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (atom 23)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (atom 23),
       (atom 25)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 23),
       (atom 25)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 23),
       (atom 25)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 23)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_55 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_56 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (imp (atom 19) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_57 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (atom 19)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_58 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (atom 23) bot),
       (atom 2),
       (atom 19),
       (imp (conj (atom 2) (atom 25)) (atom 12))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 42 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 25),
       (atom 19)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.head _))
    (.use (.head _))))))))

theorem menu_2 :
    valid
      [(conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 23),
       (imp (atom 19) bot)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))

theorem menu_3 :
    valid
      [(conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 23),
       (atom 25)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _) (.tail _ (.head _)) (.use
    (.head _)))))))))

theorem menu_4 :
    valid
      [(conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (imp (atom 23) bot),
       (atom 19)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 19)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _))))))) (.use (.head _)))))))))))))

theorem menu_6 :
    valid
      [(atom 19),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_7 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 23)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))) (.use (.head _)))))))))))))

theorem menu_8 :
    valid
      [(conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 23),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (imp (atom 23) bot),
       (atom 25)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.absurd (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.absurd (.head _)))))

theorem menu_10 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 25),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))))))))))))

theorem menu_11 :
    ¬valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0] rfl

theorem menu_12 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head
    _) (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.absurd (.head _))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))))))))

theorem menu_13 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 25)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.step (.head _) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.absurd (.head _))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _)
    (.tail _ (.head _)) (.absurd (.head _)))))))))))

theorem menu_14 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (imp (atom 23) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.absurd (.head _)))))))))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))))

theorem menu_15 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (imp (atom 23) bot),
       (atom 25)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd
    (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.absurd (.head _)))))

theorem menu_16 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 25),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))

theorem menu_17 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd (.head
    _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))))))))

theorem menu_18 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail
    _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))))))))

theorem menu_19 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 25)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd
    (.head _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.head _))
    (.absurd (.head _)))))))))))

theorem menu_20 :
    valid
      [(conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (imp (atom 23) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.absurd (.head _)))))

theorem menu_21 :
    valid
      [(conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 19)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _)))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.head _)))))) (.use (.head _))))))))))))

theorem menu_22 :
    valid
      [(conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19)))),
       (atom 23)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.use (.head _))))))))))))

theorem menu_23 :
    ¬valid
      [(conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0] rfl

theorem menu_24 :
    ¬valid
      [(conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0] rfl

theorem menu_25 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _))))))))))))))

theorem menu_26 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (imp (atom 23) bot),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.absurd (.head _))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.tail _ (.head _)) (.absurd (.head _))))))))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))))

theorem menu_27 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head _))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))) (.use
    (.head _)))))))))))))

theorem menu_28 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _)
    (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))))))))))))

theorem menu_29 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 2),
       (imp (atom 23) bot),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.cases_on_or (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.absurd
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.absurd (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))))

theorem menu_30 :
    valid
      [(conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.use (.head _))))))))))))

theorem menu_31 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (atom 23),
       (imp (atom 19) bot)]
      bot :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))

theorem menu_32 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))))

theorem menu_33 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (atom 23),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head
    _)))))))

theorem menu_34 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _)
    (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))))))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.absurd (.head _)))))))

theorem menu_35 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (imp (atom 23) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd
    (.head _))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _)))))

theorem menu_36 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0] rfl

theorem menu_37 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))) (.step (.tail _
    (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.absurd (.head _)))))))

theorem menu_38 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (conj (atom 2) (conj (imp (atom 19) bot) (atom 10)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))

theorem menu_39 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (imp (atom 23) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.absurd (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.absurd (.head _)))))

theorem menu_40 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (conj (conj (imp (atom 12) (conj (atom 2) (atom 25))) (imp (conj (atom 2) (atom 25)) (atom 12)))
         (conj (imp (atom 13) (conj (atom 2) (atom 19))) (imp (conj (atom 2) (atom 19)) (atom
         13)))),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0] rfl

theorem menu_41 :
    ¬valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (imp (conj (atom 2) (atom 25)) (atom 12)),
       (atom 2),
       (conj (conj (imp (atom 25) (imp (atom 23) bot)) (imp (imp (atom 23) bot) (atom 25))) (conj (imp
         (atom 19) (atom 23)) (imp (atom 23) (atom 19))))]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0] rfl

theorem menu_42 :
    valid
      [(conj (imp (atom 23) (atom 19)) (imp (imp (atom 23) bot) (atom 25))),
       (conj (imp (atom 2) (disj (atom 12) (atom 13))) (imp (disj (atom 12) (atom 13)) (atom 2))),
       (conj (imp (atom 12) (atom 25)) (imp (atom 13) (atom 19))),
       (conj (imp (atom 10) (imp (atom 12) bot)) (imp (imp (atom 12) bot) (atom 10))),
       (atom 2),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) (atom 23)) (imp (atom 23) (atom 10))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.head _)) (.step (.tail _
    (.head _)) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.absurd (.head _))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd
    (.head _)))))))

end Tests.Persistence.HappinessOfFish
