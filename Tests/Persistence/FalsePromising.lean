module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · FalsePromising (015)

One actual needy deceiver and one honest routine applicant face one clerk. A single honest
exception may share the warning in the clerk’s information set. Repayment, utility and duty are
outside the test.

 1  b  clerk finances separately identified routine offer
 7  h  honest needy exception compatible with warning
10  k  clerk knows the rule
11  l  clerk lends on warned promise
13  n  clerk recognizes need
14  o  honest routine offer could be confused with warned offer
15  p  sincerity possible for warned offer
20  u  all actually needy applicants deceive
22  w  compatible honest offers carry majority weight
-/

namespace Tests.Persistence.FalsePromising

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 41 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_2 :
    valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (atom 10)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _))))))))))))

theorem stage_3 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (atom 10)]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (imp (atom 10) bot)]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot)]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7)]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7)]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_8 :
    valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (imp (atom 22) bot)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))))))

theorem stage_9 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (imp (atom 22) bot)]
      (conj (imp (atom 11) bot) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_10 :
    valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (imp (atom 22) bot),
       (atom 1)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))))))

theorem stage_11 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (imp (atom 22) bot),
       (atom 1)]
      (conj (imp (atom 11) bot) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (atom 1)]
      (imp (atom 11) bot) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (atom 1)]
      (conj (imp (atom 11) bot) (imp (atom 1) bot)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_14 :
    valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (atom 1)]
      (conj (imp (imp (atom 22) bot) (imp (atom 11) bot)) (conj (atom 1) (atom 15))) :=
  (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))) (.both (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use
    (.head _)))))))

theorem stage_15 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (atom 20) (atom 13)),
       (imp (atom 10) (atom 20)),
       (imp (atom 22) bot)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head
    _))))))

theorem stage_16 :
    ¬valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11)))]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    ¬valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 10) (atom 20)),
       (imp (atom 22) bot)]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (conj (atom 7) (imp (atom 22) bot)) (conj (imp (atom 11) bot) (atom 1)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _)))))))))))))

theorem stage_20 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (atom 20) (atom 13)),
       (imp (atom 10) (atom 20)),
       (imp (atom 22) bot),
       (atom 11)]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.use (.head _)))))

theorem stage_21 :
    valid
      [(imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (atom 20) (atom 13)),
       (imp (atom 22) bot)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.use (.head _))))))

theorem stage_22 :
    ¬valid
      [(imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11)))]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    ¬valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 22) bot)]
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (conj (atom 7) (imp (atom 22) bot)) (conj (imp (atom 11) bot) (atom 1)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.use (.head _))) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _)))))))))))))

theorem stage_26 :
    valid
      [(imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (atom 20) (atom 13)),
       (imp (atom 22) bot),
       (atom 11)]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _)))))

theorem stage_27 :
    valid
      [(conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 22) bot)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))

theorem stage_28 :
    ¬valid
      []
      (imp (atom 11) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 22) bot),
       (conj (conj (atom 7) (imp (atom 22) bot)) (conj (imp (atom 11) bot) (atom 1)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 22) bot),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))))

theorem stage_31 :
    valid
      [(conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 22) bot),
       (atom 11)]
      bot :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))

theorem stage_32 :
    ¬valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (imp (atom 10) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (imp (atom 22) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (imp (atom 22) bot),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 20),
       (imp (atom 10) (atom 20)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (imp (atom 14) bot),
       (atom 7),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0] rfl

/- Assumption menu certificates · 12 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 22) bot)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 10) bot),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))

theorem menu_3 :
    valid
      [(imp (atom 10) bot),
       (imp (atom 22) bot),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _)))))

theorem menu_4 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (atom 10),
       (atom 7)]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _))))

theorem menu_5 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (atom 7),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))

theorem menu_6 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (atom 7),
       (imp (atom 22) bot),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))

theorem menu_7 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (atom 10),
       (imp (atom 14) bot)]
      (imp (atom 11) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.use (.head _))))))))))

theorem menu_8 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (imp (atom 14) bot),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _))))))))))))

theorem menu_9 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (atom 10),
       (imp (atom 14) bot)]
      (imp (atom 11) bot) :=
  (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head
    _)))))))))))

theorem menu_10 :
    valid
      [(imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (conj (conj (atom 10) (atom 13)) (atom 11))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))) (.step (.tail _ (.head _))
    (.head _) (.use (.head _)))))))))))))

theorem menu_11 :
    valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (conj (imp (atom 11) (atom 15)) (imp (atom 15) (atom 11))),
       (atom 10)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.use (.head _))))))))))))

theorem menu_12 :
    valid
      [(conj (atom 20) (atom 13)),
       (imp (atom 10) (imp (atom 7) bot)),
       (imp (atom 13) (imp (atom 14) bot)),
       (conj (imp (atom 15) (disj (atom 7) (atom 14))) (imp (disj (atom 7) (atom 14)) (atom 15))),
       (imp (atom 22) (atom 15)),
       (conj (imp (atom 11) (atom 22)) (imp (atom 22) (atom 11))),
       (atom 10)]
      (imp (atom 11) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))))

end Tests.Persistence.FalsePromising
