module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Recognition (026)

One living worker answers one lord under force and then freely. Refusal can reflect strategic
silence. Neither the lord's aim nor reciprocal standing is observed.

 0  a  initial endorsement
 1  b  later endorsement
 5  f  initial coercion
 7  h  protected hearing
14  o  initial obedience
17  r  later affirmative answer
18  s  later strategic withholding
22  w  employer can monitor the hearing
-/

namespace Tests.Persistence.Recognition

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 58 -/

theorem stage_1 :
    valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))

theorem stage_2 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17)))]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17)))]
      (imp (atom 1) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))

theorem stage_4 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17)))]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17)))]
      (imp (atom 1) bot) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot))]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot))]
      (imp (atom 1) bot) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (atom 7)]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (atom 7)]
      (imp (atom 1) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))))

theorem stage_10 :
    valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (atom 7),
       (imp (atom 0) (atom 1))]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.use (.head _))))))))))

theorem stage_11 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 0) (atom 1))]
      (imp (atom 0) bot) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0))]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0))]
      (conj (atom 14) (imp (atom 1) bot)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7)]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7)]
      (conj (atom 14) (imp (atom 1) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))

theorem stage_16 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7)]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7)]
      (conj (atom 14) (imp (atom 1) bot)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_18 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7),
       (imp (atom 22) bot)]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7),
       (imp (atom 22) bot)]
      (conj (atom 14) (imp (atom 1) bot)) :=
  (.both (.unpack (.tail _ (.head _)) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.use (.head _))))))))))))

theorem stage_20 :
    valid
      [(conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.use (.head _))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17)))]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (atom 5) (conj (atom 14) (conj (imp (atom 0) bot) (imp (atom 1) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (atom 0) (conj (imp (atom 1) bot) (conj (atom 7) (imp (atom 22) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (atom 0)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))

theorem stage_26 :
    valid
      [(atom 5),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.use (.head _))))))))

theorem stage_27 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17)))]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (atom 5) (conj (atom 14) (conj (imp (atom 0) bot) (imp (atom 1) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (atom 0) (conj (imp (atom 1) bot) (conj (atom 7) (imp (atom 22) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(atom 5),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (atom 0)]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))

theorem stage_32 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))

theorem stage_33 :
    ¬valid
      []
      (imp (atom 0) bot) :=
  counter [7] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 5) (conj (atom 14) (conj (imp (atom 0) bot) (imp (atom 1) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 0) (conj (imp (atom 1) bot) (conj (atom 7) (imp (atom 22) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (atom 0)]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))

theorem stage_37 :
    valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (atom 5),
       (imp (atom 17) bot)]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.use (.head _))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(atom 5),
       (imp (atom 17) bot)]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (atom 5) (conj (atom 14) (conj (imp (atom 0) bot) (imp (atom 1) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_41 :
    valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (conj (atom 0) (conj (imp (atom 1) bot) (conj (atom 7) (imp (atom 22) bot))))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))

theorem stage_42 :
    valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (atom 5),
       (imp (atom 17) bot),
       (atom 0)]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.use (.head _)))))))

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (atom 5),
       (imp (atom 17) bot)]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17)))]
      (imp (atom 0) bot) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (atom 5) (conj (atom 14) (conj (imp (atom 0) bot) (imp (atom 1) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (atom 0) (conj (imp (atom 1) bot) (conj (atom 7) (imp (atom 22) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (atom 5),
       (imp (atom 17) bot),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (atom 7),
       (imp (atom 0) (atom 1))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 0) (atom 1))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 7) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_57 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_58 :
    ¬valid
      [(atom 5),
       (conj (imp (atom 14) (disj (atom 5) (atom 0))) (imp (disj (atom 5) (atom 0)) (atom 14))),
       (imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (imp (atom 1) (atom 0)),
       (atom 7),
       (imp (atom 22) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 6 -/

theorem menu_1 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (atom 1)) (imp (atom 1) (atom 17))),
       (imp (atom 0) (atom 1))]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _)))))))

theorem menu_3 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (atom 7) (imp (atom 18) bot)),
       (atom 7)]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _)))))))))))

theorem menu_4 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (atom 7),
       (imp (atom 22) bot)]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.head
    _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head
    _)))))))))))))

theorem menu_5 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 0) (atom 1)),
       (imp (atom 7) (imp (atom 18) bot)),
       (atom 7)]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _))))))))))

theorem menu_6 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 17) (conj (atom 1) (imp (atom 18) bot))) (imp (conj (atom 1) (imp (atom 18) bot))
         (atom 17))),
       (imp (atom 0) (atom 1)),
       (imp (conj (atom 7) (imp (atom 22) bot)) (imp (atom 18) bot)),
       (atom 7),
       (imp (atom 22) bot)]
      (imp (atom 0) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _))))))))))))

end Tests.Persistence.Recognition
