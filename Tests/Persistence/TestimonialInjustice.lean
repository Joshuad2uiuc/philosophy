module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · TestimonialInjustice (096)

Actual credit is grade one or two. Removing a targeted prejudice gives two or three. Evidence
warrants two or three. Acceptance starts at two and explicit attribution at three.

 0  a  actual grade is two
 1  b  removal raises the grade
 2  c  attribution is restored by removal
 9  j  an independent audit finds a wrong to the speaker in this exchange
11  l  some warranted response was lost
17  r  removing prejudice gives three
19  t  acceptance changes after removal
22  w  evidence warrants three
-/

namespace Tests.Persistence.TestimonialInjustice

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 1)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1)]
      (atom 11) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 2)]
      (atom 11) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 2),
       (atom 22)]
      (atom 11) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))))))))

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 2),
       (atom 22)]
      (imp (atom 11) (atom 19)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _)))))))))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22)]
      (imp (atom 11) (atom 19)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22),
       (atom 0)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _)))))))))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22),
       (atom 0)]
      (imp (atom 11) (atom 19)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22),
       (atom 0)]
      (imp (atom 11) (atom 9)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 0)]
      (atom 11) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 0)]
      (imp (atom 11) (atom 9)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 0)]
      (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.absurd (.head
    _)))) (.unpack (.head _) (.use (.tail _ (.head _))))))))) (.intro_imp (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail
    _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))))))))))))))

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 0)]
      (atom 11) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 0)]
      (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 0)]
      (conj (imp (atom 11) (conj (atom 1) (atom 22))) (imp (conj (atom 1) (atom 22)) (atom 11))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.absurd (.head _))))
    (.unpack (.head _) (.use (.tail _ (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11)))]
      (atom 11) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11)))]
      (conj (imp (atom 11) (conj (atom 1) (atom 22))) (imp (conj (atom 1) (atom 22)) (atom 11))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11)))]
      (conj (imp (atom 11) (conj (atom 1) (disj (atom 22) (imp (atom 0) bot)))) (imp (conj (atom
      1) (disj (atom 22) (imp (atom 0) bot))) (atom 11))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.take_right (.use (.head _)))) (.unpack (.head _) (.take_left (.use (.tail _
    (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _)))))))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 22),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 1)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _)))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 22)]
      (atom 11) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 1)]
      (atom 11) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (atom 22) (conj (atom 11) (imp (atom 19) bot))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 22),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 1)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 1),
       (atom 22),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11)))]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _)))))))))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 1),
       (atom 22)]
      (atom 11) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11)))]
      (atom 11) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 1),
       (atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (atom 22) (conj (atom 11) (imp (atom 19) bot))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 1),
       (atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (atom 1),
       (atom 22),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11)))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_32 :
    valid
      [(atom 22),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 2)]
      (atom 11) :=
  (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))

theorem stage_33 :
    ¬valid
      [(atom 22)]
      (atom 11) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 2)]
      (atom 11) :=
  (.unpack (.head _) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem stage_35 :
    ¬valid
      [(atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (atom 22) (conj (atom 11) (imp (atom 19) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    valid
      [(atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_37 :
    ¬valid
      [(atom 22),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 2)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(atom 1),
       (atom 22)]
      (atom 11) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (conj (conj (atom 0) (atom 17)) (conj (atom 22) (conj (atom 11) (imp (atom 19) bot))))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head
    _)))))))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 1)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 2)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 2),
       (atom 22)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22),
       (atom 0)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 0)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 10 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 2)]
      (atom 11) :=
  (.unpack (.head _) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_2 :
    valid
      [(conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_3 :
    valid
      [(atom 2),
       (atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_4 :
    valid
      [(conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 2),
       (atom 22)]
      (atom 11) :=
  (.unpack (.head _) (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _)))))))

theorem menu_5 :
    valid
      [(atom 22),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_6 :
    valid
      [(conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (conj (conj (atom 0) (atom 17)) (conj (imp (atom 22) bot) (atom 11)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.use (.head _)))))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 1),
       (atom 0)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22),
       (atom 0)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.absurd (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _))))))))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (atom 2))) (imp (disj (atom 19) (atom 2)) (atom 11))),
       (atom 1)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 1) (disj (imp (atom 0) bot) (atom 17))) (imp (disj (imp (atom 0) bot) (atom 17))
         (atom 1))),
       (conj (imp (atom 19) (imp (atom 0) bot)) (imp (imp (atom 0) bot) (atom 19))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 11) (disj (atom 19) (conj (atom 2) (atom 22)))) (imp (disj (atom 19) (conj (atom
         2) (atom 22))) (atom 11))),
       (atom 1),
       (atom 22)]
      (atom 11) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _)))))))))))))

end Tests.Persistence.TestimonialInjustice
