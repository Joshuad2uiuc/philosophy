module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · FreeSpeech (092)

A bystander answers the original question correctly. Test one further application of the same
doctrine and a separate context-sensitive protection rule.

 4  e  an excited crowd is outside the dealer's house
 7  h  the utterance incites harm
 9  j  bystander can justify the new application
11  l  a live critic is present
13  n  challenge goes beyond the rehearsal script
15  p  this occasion qualifies for protection under the test
17  r  critic supplies a relevant reply
18  s  script supplies the needed distinction
20  u  bystander takes up the distinction
-/

namespace Tests.Persistence.FreeSpeech

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 58 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (imp (atom 13) bot)]
      (atom 9) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_3 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 11) bot),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (imp (atom 13) bot)]
      (atom 9) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 11) bot),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13),
       (atom 11)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13),
       (atom 11)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem stage_10 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20)]
      (atom 15) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4))]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4))]
      (atom 15) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (atom 4)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (atom 4)]
      (atom 15) :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_16 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (imp (atom 4) bot)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem stage_17 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (imp (atom 4) bot)]
      (atom 15) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (imp (atom 4) bot)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (imp (atom 4) bot)]
      (atom 15) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (imp (atom 4) bot)]
      (imp (atom 9) (atom 15)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _)
    (.use (.head _))))) (.use (.head _)))))))

theorem stage_21 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (conj (atom 4) (atom 7)) (conj (atom 9) (imp (atom 15) bot)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      (atom 9) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (conj (atom 4) (atom 7)) (conj (atom 9) (imp (atom 15) bot)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _)))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_33 :
    valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9)))]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))))

theorem stage_34 :
    ¬valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (conj (atom 4) (atom 7)) (conj (atom 9) (imp (atom 15) bot)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))))

theorem stage_38 :
    ¬valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_39 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 11)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 11)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (conj (conj (atom 4) (atom 7)) (conj (atom 9) (imp (atom 15) bot)))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_43 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))))))))))))

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 11)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (atom 11),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (imp (atom 13) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 11) bot),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (imp (atom 13) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 11) bot),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13),
       (atom 11)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13),
       (atom 11)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (atom 9)) (imp (atom 9) (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_54 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_55 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_56 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (atom 4)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_57 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (imp (atom 4) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 7, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_58 :
    ¬valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (imp (atom 17) (atom 11)),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (imp (atom 15) (conj (atom 9) (imp (atom 7) bot))) (imp (conj (atom 9) (imp (atom 7) bot))
         (atom 15))),
       (atom 13),
       (atom 11),
       (atom 20),
       (imp (atom 7) (atom 4)),
       (imp (atom 4) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 13 -/

theorem menu_1 :
    valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9)))]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))))

theorem menu_2 :
    valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(atom 11),
       (imp (atom 13) bot),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_4 :
    valid
      [(conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (imp (atom 13) bot),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_5 :
    valid
      [(conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (imp (atom 13) bot),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_6 :
    valid
      [(atom 11),
       (conj (imp (atom 17) (atom 11)) (imp (atom 11) (atom 17))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (atom 20)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (imp (atom 13) bot),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_8 :
    valid
      [(imp (atom 13) bot),
       (atom 20),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))

theorem menu_9 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (imp (atom 13) bot)]
      (atom 9) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (disj (atom 18) (atom 17))) (imp (disj (atom 18) (atom 17)) (atom 9))),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))))

theorem menu_11 :
    valid
      [(imp (atom 13) bot),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))

theorem menu_12 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (imp (atom 13) bot),
       (atom 20)]
      (atom 9) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))

theorem menu_13 :
    valid
      [(conj (imp (atom 18) (imp (atom 13) bot)) (imp (imp (atom 13) bot) (atom 18))),
       (conj (imp (atom 9) (conj (atom 20) (disj (atom 18) (atom 17)))) (imp (conj (atom 20) (disj (atom
         18) (atom 17))) (atom 9))),
       (conj (atom 13) (conj (atom 9) (imp (atom 17) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))

end Tests.Persistence.FreeSpeech
