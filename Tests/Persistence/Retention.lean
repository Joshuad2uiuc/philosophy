module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Retention (097)

Both phrases start at 3 and end at 1. Each has one or two interior pitches drawn from 0 and 2.
They have the same length. An absent earlier interior note is encoded as zero.

 0  a  first earlier interior pitch is 2
 1  b  second earlier interior pitch is 2
 5  f  the penultimate occurrence fades from both reports
 7  h  both phrases have two interior notes
12  m  full unordered past pitch bags match
21  v  the surviving unordered reports match
23  x  first penultimate pitch is 2
24  y  second penultimate pitch is 2
-/

namespace Tests.Persistence.Retention

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 52 -/

theorem stage_1 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_2 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.absurd (.head
    _))) (.use (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head _))))))))))) (.intro_imp
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.absurd (.head _))) (.use (.head
    _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.absurd (.head _))))))))))))

theorem stage_3 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_4 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (atom 21)]
      (imp (atom 12) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head
    _))) (.use (.head _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd
    (.head _))) (.use (.head _))))))))))))))

theorem stage_5 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_6 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21)]
      (imp (atom 12) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_7 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_8 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot)]
      (imp (atom 12) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_9 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_10 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 12) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.absurd (.head _))))
    (.use (.head _))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.absurd (.head _))) (.use (.head _))))))))))))

theorem stage_11 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 21) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_12 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (atom 5) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))) (.head _) (.absurd (.head _)))) (.use (.head _)))))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.head _) (.absurd (.head _)))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.absurd (.head _)))
    (.use (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head _))))))))))

theorem stage_13 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (atom 5) bot)]
      (imp (atom 21) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.absurd (.head _)))) (.use (.head
    _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.absurd (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.absurd
    (.head _))) (.use (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.absurd (.head
    _)))))))))))

theorem stage_14 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (atom 5) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _
    (.head _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.absurd (.head
    _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head
    _) (.use (.tail _ (.head _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _)
    (.absurd (.head _)))))))))))

theorem stage_15 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (atom 5) bot)]
      (imp (atom 21) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _
    (.head _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.absurd
    (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head
    _) (.use (.tail _ (.head _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.absurd (.head _))))))))))))

theorem stage_16 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 5) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_17 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 5) bot)]
      (imp (atom 21) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 21),
       (imp (atom 5) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_19 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 21),
       (imp (atom 5) bot)]
      (imp (atom 21) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_20 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 21),
       (imp (atom 5) bot)]
      (conj (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0)))) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
      0))) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))))) :=
  (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.cases_on_or (.tail _ (.head _)) (.use (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.use (.head
    _))))))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.cases_on_or (.tail _
    (.head _)) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.unpack (.head _) (.use (.head _))))))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head
    _)))))))))))) (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _
    (.head _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head _))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _ (.head _))))))) (.use (.head
    _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.absurd (.head _)))))))))))))

theorem stage_21 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 21)]
      (conj (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (conj (imp (atom 0)
      (atom 1)) (imp (atom 1) (atom 0)))) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom
      0))) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12)))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_25 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (conj (atom 7) (atom 12)) (conj (imp (atom 5) bot) (imp (conj (imp (atom 23) (atom 24)) (imp
         (atom 24) (atom 23))) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_26 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _))) (.use (.head _))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))) (.use (.head _)))))))))))))))

theorem stage_27 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (imp (atom 0) bot),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.absurd (.head _))) (.use (.head _))))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.absurd (.head _))))))))))) (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.absurd (.head _))) (.use (.head
    _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.absurd (.head _))))))))))))

theorem stage_29 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (imp (atom 0) bot)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_30 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (imp (atom 0) bot),
       (conj (conj (atom 7) (atom 12)) (conj (imp (atom 5) bot) (imp (conj (imp (atom 23) (atom 24)) (imp
         (atom 24) (atom 23))) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_31 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (imp (atom 0) bot),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _))) (.use (.head _))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))) (.use (.head _)))))))))))))))

theorem stage_32 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (imp (atom 0) bot),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(atom 7),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 5) bot),
       (atom 21),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _
    (.head _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.absurd (.head _)))))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _ (.head
    _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.absurd (.head _)))))))))))

theorem stage_34 :
    ¬valid
      [(atom 7)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_35 :
    valid
      [(conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 5) bot),
       (atom 21),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _
    (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _ (.head _))))))) (.use (.head
    _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _ (.head
    _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _)))))))))))

theorem stage_36 :
    ¬valid
      [(atom 7),
       (conj (conj (atom 7) (atom 12)) (conj (imp (atom 5) bot) (imp (conj (imp (atom 23) (atom 24)) (imp
         (atom 24) (atom 23))) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_37 :
    valid
      [(atom 7),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_38 :
    ¬valid
      [(atom 7),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 5) bot),
       (atom 21),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21)))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 7) bot),
       (imp (atom 5) bot),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (conj (conj (atom 7) (atom 12)) (conj (imp (atom 5) bot) (imp (conj (imp (atom 23) (atom 24)) (imp
         (atom 24) (atom 23))) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_42 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _))) (.use (.head _))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))) (.use (.head _)))))))))))))))

theorem stage_43 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 0) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (atom 21),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 21),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

/- Assumption menu certificates · 8 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 5) bot),
       (atom 21),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _
    (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _ (.head _))))))) (.use (.head
    _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.absurd (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.unpack (.head _) (.use (.tail _ (.head
    _))))))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _)))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (atom 7),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_3 :
    valid
      [(conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (atom 7),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_4 :
    valid
      [(atom 7),
       (imp (atom 5) bot),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_5 :
    valid
      [(atom 7),
       (atom 21),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_6 :
    valid
      [(atom 7),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_7 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (conj (imp (atom 7) bot) (atom 12)) (imp (conj (imp (atom 23) (atom 24)) (imp (atom 24)
         (atom 23))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _))) (.use (.head _))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.absurd (.head _))) (.use (.head _))))) (.use (.head _)))))))))))))))

theorem menu_8 :
    valid
      [(imp (imp (atom 7) bot) (conj (imp (atom 0) bot) (imp (atom 1) bot))),
       (conj (imp (atom 12) (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23)))))) (imp (conj (conj (imp (conj (atom 0) (atom 23)) (conj (atom 1) (atom 24))) (imp
         (conj (atom 1) (atom 24)) (conj (atom 0) (atom 23)))) (conj (imp (disj (atom 0) (atom
         23)) (disj (atom 1) (atom 24))) (imp (disj (atom 1) (atom 24)) (disj (atom 0) (atom
         23))))) (atom 12))),
       (conj (imp (atom 21) (disj (conj (imp (atom 5) bot) (atom 12)) (conj (atom 5) (conj (imp (atom 0)
         (atom 1)) (imp (atom 1) (atom 0)))))) (imp (disj (conj (imp (atom 5) bot) (atom 12))
         (conj (atom 5) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))))) (atom 21))),
       (imp (atom 7) bot),
       (imp (atom 5) bot),
       (atom 21)]
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) :=
  (.both (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.absurd (.head
    _))) (.use (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head _))))))))))) (.intro_imp
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.absurd (.head _))) (.use (.head
    _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.absurd (.head _))))))))))))

end Tests.Persistence.Retention
