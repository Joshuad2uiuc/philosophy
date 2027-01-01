module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · TheGiven (028)

One green token produced reliably. A separate lamp check would warn if consulted. Warning may
mislead on this occasion. Suspension is the agent's response in that trial, not a theory of
knowledge.

 0  a  check accessible
 2  c  independent evidence of diagnostic accuracy
 6  g  agent understands the lighting dependence
12  m  agent follows a mandatory stop instruction
17  r  reliable initial production
18  s  agent would suspend after consulting the available check
20  u  agent would heed a warning
22  w  check would warn
-/

namespace Tests.Persistence.TheGiven

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 42 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18)))]
      (atom 18) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (atom 2)]
      (atom 18) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head
    _))))))))))

theorem stage_3 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2)]
      (atom 18) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2)]
      (imp (atom 18) (atom 6)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (conj (imp (atom 20) (disj (atom 6) (atom 12))) (imp (disj (atom 6) (atom 12)) (atom 20)))]
      (atom 18) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (conj (imp (atom 20) (disj (atom 6) (atom 12))) (imp (disj (atom 6) (atom 12)) (atom 20)))]
      (imp (atom 18) (atom 6)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 7, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (conj (imp (atom 20) (disj (atom 6) (atom 12))) (imp (disj (atom 6) (atom 12)) (atom 20))),
       (imp (atom 12) bot)]
      (atom 18) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (conj (imp (atom 20) (disj (atom 6) (atom 12))) (imp (disj (atom 6) (atom 12)) (atom 20))),
       (imp (atom 12) bot)]
      (imp (atom 18) (atom 6)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.head _)) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.absurd (.head _))))))))))

theorem stage_9 :
    valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (conj (imp (atom 20) (disj (atom 6) (atom 12))) (imp (disj (atom 6) (atom 12)) (atom 20))),
       (imp (atom 12) bot)]
      (imp (atom 6) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.use (.head _))))))))))))))

theorem stage_10 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (atom 12) bot)]
      (atom 18) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (atom 12) bot)]
      (imp (atom 6) (atom 18)) :=
  counter [7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12)))]
      (atom 18) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12)))]
      (imp (atom 6) (atom 18)) :=
  counter [7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      (atom 18) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_15 :
    valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      (imp (atom 6) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))

theorem stage_16 :
    ¬valid
      [(conj (atom 17) (atom 22)),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      (atom 18) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    ¬valid
      [(conj (atom 17) (atom 22)),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      (imp (atom 6) (atom 18)) :=
  counter [0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_18 :
    valid
      [(conj (atom 17) (atom 22)),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      (imp (conj (atom 0) (atom 6)) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))))

theorem stage_19 :
    ¬valid
      [(conj (atom 17) (atom 22)),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (atom 17) (atom 22)),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      (imp (conj (atom 0) (atom 6)) (atom 18)) :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (conj (atom 17) (conj (atom 0) (atom 22))),
       (atom 2)]
      (atom 18) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _))))))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18)))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (atom 2)]
      (atom 18) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (conj (atom 12) (conj (atom 18) (imp (atom 6) bot)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (conj (atom 0) (conj (atom 6) (conj (imp (atom 2) bot) (imp (atom 18) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (conj (atom 17) (conj (atom 0) (atom 22))),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(atom 2)]
      (atom 18) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (conj (atom 12) (conj (atom 18) (imp (atom 6) bot)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (conj (atom 0) (conj (atom 6) (conj (imp (atom 2) bot) (imp (atom 18) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      []
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (atom 12) (conj (atom 18) (imp (atom 6) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 0) (conj (atom 6) (conj (imp (atom 2) bot) (imp (atom 18) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (conj (imp (atom 20) (disj (atom 6) (atom 12))) (imp (disj (atom 6) (atom 12)) (atom 20)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (conj (imp (atom 20) (disj (atom 6) (atom 12))) (imp (disj (atom 6) (atom 12)) (atom 20))),
       (imp (atom 12) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (atom 12) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 17) (atom 22)),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (atom 2),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 17) (atom 22)),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 20))) (imp (conj (conj (atom 0) (atom
         22)) (atom 20)) (atom 18))),
       (imp (atom 20) (disj (atom 6) (atom 12))),
       (imp (conj (atom 6) (atom 2)) (atom 20))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 1 -/

theorem menu_1 :
    valid
      [(conj (atom 17) (conj (atom 0) (atom 22))),
       (conj (imp (atom 18) (conj (conj (atom 0) (atom 22)) (atom 2))) (imp (conj (conj (atom 0) (atom
         22)) (atom 2)) (atom 18))),
       (atom 2)]
      (atom 18) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head
    _))))))))))

end Tests.Persistence.TheGiven
