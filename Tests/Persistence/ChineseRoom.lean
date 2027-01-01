module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ChineseRoom (019)

Both layouts run the same successful script. The ordinary candidates are layout-specific. Each may
also host a guest. Identity between guest tokens is an extra condition for a single continuing
subject.

 0  a  ledger guest understands
 1  b  memory guest understands
 8  i  guest tokens belong to one continuing subject
11  l  ledger system understands
12  m  memorized process understands
14  o  operator understands
17  r  ledger organization qualifies a guest
18  s  memory organization qualifies a guest
-/

namespace Tests.Persistence.ChineseRoom

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 40 -/

theorem stage_1 :
    valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.use (.head _))))))))

theorem stage_2 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_3 :
    valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _))))))))

theorem stage_4 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_5 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18))]
      (imp (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_6 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18))]
      (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_7 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8)]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_8 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8)]
      (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_9 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_10 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_11 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_12 :
    valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.both (.both (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _)))) (.both (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.use (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.use (.tail _ (.head _)))))))

theorem stage_13 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_14 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_15 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_16 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_17 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18)))),
       (imp (atom 11) (atom 12))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_18 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18)))),
       (imp (atom 11) (atom 12))]
      (conj (atom 8) (conj (conj (atom 0) (atom 17)) (conj (atom 1) (atom 18)))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_19 :
    valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18)))),
       (imp (atom 11) (atom 12))]
      (conj (conj (atom 0) (atom 1)) (imp (atom 11) bot)) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))) (.unpack
    (.head _) (.use (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.unpack
    (.head _) (.use (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))

theorem stage_20 :
    valid
      [(imp (atom 12) (atom 14)),
       (imp (atom 14) bot),
       (imp (atom 11) (atom 12)),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.use (.head _))))))))

theorem stage_21 :
    ¬valid
      [(imp (atom 12) (atom 14))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 11) (atom 12)),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 12) (atom 14)),
       (conj (conj (imp (atom 14) bot) (imp (atom 8) bot)) (conj (conj (atom 0) (atom 17)) (conj (atom 1)
         (atom 18))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_24 :
    valid
      [(imp (atom 12) (atom 14)),
       (conj (atom 12) (imp (atom 14) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_25 :
    valid
      [(imp (atom 12) (atom 14)),
       (imp (atom 14) bot),
       (imp (atom 11) (atom 12)),
       (conj (imp (atom 17) bot) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.use (.head _)))))))

theorem stage_26 :
    valid
      [(imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (imp (atom 14) bot),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.use (.head _))))))))

theorem stage_27 :
    ¬valid
      [(imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(imp (atom 14) bot),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (conj (conj (imp (atom 14) bot) (imp (atom 8) bot)) (conj (conj (atom 0) (atom 17)) (conj (atom 1)
         (atom 18))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_30 :
    valid
      [(imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (conj (atom 12) (imp (atom 14) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_31 :
    valid
      [(imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (imp (atom 14) bot),
       (conj (imp (atom 17) bot) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.use (.head _)))))))

theorem stage_32 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (conj (imp (atom 17) bot) (atom 18))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (imp (atom 17) bot) (atom 18))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_35 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (atom 8),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (conj (atom 17) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18)))),
       (imp (atom 11) (atom 12))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (conj (imp (atom 17) bot) (atom 18))]
      (imp (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom
      18)))) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(imp (atom 12) (atom 14)),
       (conj (atom 12) (imp (atom 14) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem menu_3 :
    valid
      [(imp (atom 14) bot),
       (imp (atom 12) (atom 14)),
       (imp (atom 11) (atom 12)),
       (conj (imp (atom 17) bot) (atom 18)),
       (conj (disj (atom 11) (conj (atom 0) (atom 17))) (disj (atom 12) (conj (atom 1) (atom 18))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.use (.head _)))))))

end Tests.Persistence.ChineseRoom
