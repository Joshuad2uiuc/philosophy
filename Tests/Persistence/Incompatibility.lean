module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Incompatibility (030)

Test the empty-premise inference to blackberry. Each clash bit concerns one context with
blackberry added. Atomic auxiliaries and the two-claim context are coherent alone. Other contexts
are outside the comparison.

 0  a  two-claim test allowed
 1  b  compound test allowed
 2  c  compound triggers clash
 4  e  test detects a counterexample
 7  h  compound coherent alone
15  p  ripe singleton triggers clash
17  r  red singleton triggers clash
19  t  red and ripe jointly trigger clash
-/

namespace Tests.Persistence.Incompatibility

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 53 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))))))

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7)]
      (imp (atom 19) (atom 4)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2)))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2)))]
      (conj (atom 19) (imp (atom 4) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.head _) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.unpack (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 2) (atom 19))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 2) (atom 19))]
      (conj (atom 19) (imp (atom 4) bot)) :=
  counter [0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 2) (atom 19))]
      (conj (imp (atom 19) (atom 4)) (imp (atom 4) (atom 19))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 19) (atom 2))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head
    _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))))))))))

theorem stage_11 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 19) (atom 2))]
      (conj (imp (atom 19) (atom 4)) (imp (atom 4) (atom 19))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.head _))) (.two_rules (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _)))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2))]
      (conj (imp (atom 19) (atom 4)) (imp (atom 4) (atom 19))) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2))]
      (conj (imp (atom 19) (atom 4)) (imp (atom 4) (atom 19))) :=
  counter [0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2)),
       (atom 7)]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2)),
       (atom 7)]
      (imp (atom 4) (atom 19)) :=
  counter [0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) (atom 2)) (imp (atom 2) (atom 19))),
       (atom 7)]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))))))

theorem stage_19 :
    valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) (atom 2)) (imp (atom 2) (atom 19))),
       (atom 7)]
      (imp (atom 4) (atom 19)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd (.head _)))) (.cases_on_or
    (.head _) (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.head _)) (.use (.head _))))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (atom 0) (imp (atom 1) bot))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.use (.head _))))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(imp (imp (atom 7) bot) (atom 2)),
       (conj (atom 0) (imp (atom 1) bot))]
      (imp (atom 19) (atom 4)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (atom 19) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (atom 0) (imp (atom 1) bot)),
       (atom 19)]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (atom 0) (imp (atom 1) bot))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _
    (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot))]
      (imp (atom 19) (atom 4)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (atom 19) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head
    _)) (.use (.head _))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (atom 0) (imp (atom 1) bot)),
       (atom 19)]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_32 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))))))

theorem stage_33 :
    ¬valid
      []
      (imp (atom 19) (atom 4)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (atom 19) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.head _)) (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.cases_on_or (.head _) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head
    _))))))))))))

theorem stage_36 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 19)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    valid
      [(imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (atom 0) (imp (atom 1) bot))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))))))

theorem stage_38 :
    ¬valid
      [(imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2)))]
      (imp (atom 19) (atom 4)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (atom 0) (imp (atom 1) bot))]
      (imp (atom 19) (atom 4)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (atom 19) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    valid
      [(imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.cases_on_or (.head
    _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use
    (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head
    _))))))))))))))

theorem stage_42 :
    ¬valid
      [(imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (atom 0) (imp (atom 1) bot)),
       (atom 19)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 2) (atom 19))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 19) (atom 2))]
      bot :=
  counter [0, 7, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 19) (atom 2)),
       (atom 7)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 17) bot) (imp (atom 15) bot)),
       (imp (imp (atom 7) bot) (atom 2)),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) (atom 2)) (imp (atom 2) (atom 19))),
       (atom 7)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 12 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4)))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 2) (atom 17)) (imp (atom 17) (atom 2))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.tail _ (.head _)) (.cases_on_or (.head _) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _))))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (imp (atom 2) (atom 19)),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.cases_on_or (.head _) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) (atom 2)) (imp (atom 2) (atom 19))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.tail _ (.head _)) (.cases_on_or (.head _) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.use (.head _)))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (imp (atom 19) (atom 2))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _
    (.head _))) (.two_rules (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (atom 7),
       (conj (imp (atom 19) (atom 2)) (imp (atom 2) (atom 19)))]
      (imp (atom 19) (atom 4)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 4) (disj (disj (atom 17) (atom 15)) (disj (conj (atom 0) (atom 19)) (conj (atom
         1) (conj (atom 7) (atom 2)))))) (imp (disj (disj (atom 17) (atom 15)) (disj (conj (atom
         0) (atom 19)) (conj (atom 1) (conj (atom 7) (atom 2))))) (atom 4))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 0) bot) (atom 1)),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (atom 7),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))))

theorem menu_11 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (imp (atom 19) (atom 2)),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))))

theorem menu_12 :
    valid
      [(conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 19))),
       (conj (imp (atom 19) (atom 2)) (imp (atom 2) (atom 19))),
       (conj (imp (atom 19) bot) (conj (imp (atom 17) bot) (conj (imp (atom 15) bot) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))

end Tests.Persistence.Incompatibility
