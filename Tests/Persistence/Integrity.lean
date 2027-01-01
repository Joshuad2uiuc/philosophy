module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Integrity (088)

One prisoner is selectable. Refusal costs zero or twenty lives and shooting costs one or twenty.
Forecasts are evidence judgments, without numerical odds.

 2  c  a commitment against killing bears on Jim
15  p  Pedro would spare nineteen after the shot
17  r  Jim has decisive reason to shoot
18  s  shooting would save lives on balance
19  t  Pedro would kill all on refusal
22  w  Jim has a prospective rescue reason to shoot
23  x  Jim has good grounds to expect the threat carried out
24  y  Jim has good grounds to expect the promise kept
-/

namespace Tests.Persistence.Integrity

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 62 -/

theorem stage_1 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      (atom 18) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))

theorem stage_2 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (imp (atom 15) (atom 24))]
      (atom 18) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))

theorem stage_4 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (imp (atom 15) (atom 24))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (atom 18) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))

theorem stage_6 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (atom 22) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))))))

theorem stage_7 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (atom 18) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))

theorem stage_8 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (atom 22) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))))))

theorem stage_9 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (atom 17) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_10 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  counter [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_11 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (disj (atom 2) (imp (atom 2) bot))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))))))

theorem stage_12 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (disj (atom 15) (imp (atom 15) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 19) (imp (atom 19) bot)),
       (disj (atom 22) (imp (atom 22) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  counter [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_13 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.use (.head
    _))))))))

theorem stage_14 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (imp (imp (imp (atom 15) bot) bot) (atom 15)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19)),
       (imp (imp (imp (atom 22) bot) bot) (atom 22)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  counter [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_15 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (imp (imp (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.absurd (.head _)))))) (.use (.head _)))))))))))))

theorem stage_16 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_17 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  counter [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_18 :
    valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (disj (atom 2) (imp (atom 2) bot))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _))))))))))

theorem stage_19 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (disj (atom 15) (imp (atom 15) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 19) (imp (atom 19) bot)),
       (disj (atom 22) (imp (atom 22) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  counter [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_20 :
    valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))

theorem stage_21 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23)),
       (imp (imp (imp (atom 15) bot) bot) (atom 15)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19)),
       (imp (imp (imp (atom 22) bot) bot) (atom 22)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) :=
  counter [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_22 :
    valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (imp (imp (imp (conj (atom 22) (imp (atom 17) bot)) (atom 2)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.absurd (.head _))))))) (.use (.head _))))))

theorem stage_23 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      (imp (atom 17) (atom 18)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 7] rfl

theorem stage_24 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 19) (atom 23))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_25 :
    valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 19) (atom 23))]
      (imp (atom 17) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head
    _) (.use (.head _)))))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 19) (atom 23))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 19) (atom 23))]
      (imp (atom 17) (atom 18)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 23) (atom 19))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 23) (atom 19))]
      (imp (atom 17) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.head _)) (.use (.head _))))))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 24) (atom 15)),
       (imp (atom 23) (atom 19))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 24) (atom 15)),
       (imp (atom 23) (atom 19))]
      (imp (atom 17) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))))))))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 24) (atom 15)),
       (imp (atom 23) (atom 19))]
      (imp (atom 18) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (atom 19),
       (atom 15),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      (atom 18) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18)))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (atom 18) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (atom 18) (disj (imp (atom 19) bot) (imp (atom 15) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (atom 19),
       (atom 15),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (imp (atom 23) (atom 19)),
       (atom 19),
       (atom 15),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      (atom 18) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (imp (atom 23) (atom 19))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (imp (atom 23) (atom 19)),
       (conj (atom 18) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0] rfl

theorem stage_42 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (imp (atom 23) (atom 19)),
       (conj (atom 18) (disj (imp (atom 19) bot) (imp (atom 15) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (imp (atom 23) (atom 19)),
       (atom 19),
       (atom 15),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18)))]
      (atom 18) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))

theorem stage_45 :
    ¬valid
      [(atom 19),
       (atom 15)]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (atom 18) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_47 :
    valid
      [(atom 19),
       (atom 15),
       (conj (atom 18) (disj (imp (atom 19) bot) (imp (atom 15) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.use (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_48 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_49 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (atom 19),
       (atom 15)]
      (atom 18) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      (atom 18) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (conj (atom 18) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (conj (atom 18) (disj (imp (atom 19) bot) (imp (atom 15) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (atom 19),
       (atom 15)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (imp (atom 15) (atom 24))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_56 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (atom 22)) (imp (atom 22) (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_57 :
    ¬valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 7, 7, 7] rfl

theorem stage_58 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 15) (atom 24)),
       (imp (atom 19) (atom 23))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_59 :
    ¬valid
      [(atom 19),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 19) (atom 23))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_60 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 19) (atom 23))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_61 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (conj (imp (atom 15) (atom 24)) (imp (atom 24) (atom 15))),
       (imp (atom 23) (atom 19))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_62 :
    ¬valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (imp (atom 22) (conj (atom 23) (atom 24))) (imp (conj (atom 23) (atom 24)) (atom 22))),
       (conj (imp (atom 17) (conj (atom 22) (imp (atom 2) bot))) (imp (conj (atom 22) (imp (atom 2) bot))
         (atom 17))),
       (imp (atom 24) (atom 15)),
       (imp (atom 23) (atom 19))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(atom 19),
       (atom 15),
       (conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18)))]
      (atom 18) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))

theorem menu_2 :
    valid
      [(atom 19),
       (atom 15),
       (conj (atom 18) (disj (imp (atom 19) bot) (imp (atom 15) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.use (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_3 :
    valid
      [(conj (imp (atom 18) (conj (atom 19) (atom 15))) (imp (conj (atom 19) (atom 15)) (atom 18))),
       (conj (atom 18) (disj (imp (atom 19) bot) (imp (atom 15) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))

end Tests.Persistence.Integrity
