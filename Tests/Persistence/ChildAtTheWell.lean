module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ChildAtTheWell (087)

One observer recognizes the danger. A row separates initial alarm and a later attempt to help.
Audience enables praise. Duty and compassion can coexist. No claim about the frequency or
universality of these motives.

 0  a  immediate alarm
 2  c  compassion active
 3  d  duty active
 7  h  directed rescue attempted
15  p  seeks praise
17  r  distress at violating a rule
18  s  involuntary startle
20  u  audience present
-/

namespace Tests.Persistence.ChildAtTheWell

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 54 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7)]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot)]
      (atom 2) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.use (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd
    (.head _)))))))

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot)]
      (atom 2) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot),
       (atom 0)]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot),
       (atom 0),
       (imp (atom 18) bot)]
      (atom 2) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.absurd (.head _))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 20) bot),
       (atom 0),
       (imp (atom 18) bot)]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 20) bot),
       (atom 0),
       (imp (atom 18) bot)]
      (disj (atom 2) (atom 3)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.use (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.absurd
    (.head _)))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (atom 0),
       (imp (atom 18) bot)]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (atom 0),
       (imp (atom 18) bot)]
      (disj (atom 2) (atom 3)) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.head _) (.cases_on_or (.head _) (.take_left (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.take_right (.use (.head
    _)))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 18) bot)]
      (atom 2) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 18) bot)]
      (disj (atom 2) (atom 3)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot)]
      (atom 2) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot)]
      (disj (atom 2) (atom 3)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.use (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.absurd (.head _)))))))

theorem stage_14 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot)]
      (imp (atom 2) (atom 0)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.use (.head _)))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot)]
      (atom 2) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot)]
      (imp (atom 2) (atom 0)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot)]
      (atom 2) :=
  counter [0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot)]
      (imp (atom 2) (atom 0)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot),
       (atom 0)]
      (atom 2) :=
  counter [7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot),
       (atom 0)]
      (imp (atom 2) (atom 0)) :=
  (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))

theorem stage_21 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot),
       (atom 0),
       (imp (atom 17) bot)]
      (atom 2) :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _)) (.absurd (.head _))))))

theorem stage_22 :
    valid
      [(imp (atom 18) bot),
       (conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (atom 0)]
      (atom 2) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))

theorem stage_23 :
    ¬valid
      [(imp (atom 18) bot)]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (atom 0)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (atom 3) (imp (atom 2) bot))) (conj (conj
         (atom 0) (imp (atom 18) bot)) (atom 17)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(imp (atom 18) bot),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))
         (atom 18))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))

theorem stage_27 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (atom 0)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(atom 7),
       (imp (atom 18) bot),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 0)]
      (atom 2) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))

theorem stage_29 :
    ¬valid
      [(atom 7),
       (imp (atom 18) bot)]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 0)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      [(atom 7),
       (imp (atom 18) bot),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (atom 3) (imp (atom 2) bot))) (conj (conj
         (atom 0) (imp (atom 18) bot)) (atom 17)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(atom 7),
       (imp (atom 18) bot),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))
         (atom 18))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.use (.head _))))

theorem stage_33 :
    ¬valid
      [(atom 7),
       (imp (atom 18) bot),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 0)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(imp (atom 18) bot),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 0)]
      (atom 2) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.absurd (.head _))))))

theorem stage_35 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 0)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (atom 0),
       (imp (atom 18) bot),
       (imp (atom 17) bot)]
      (atom 2) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _
    (.head _)) (.absurd (.head _)))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0)))]
      (atom 2) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 7),
       (atom 0),
       (imp (atom 18) bot),
       (imp (atom 17) bot)]
      (atom 2) :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (atom 3) (imp (atom 2) bot))) (conj (conj
         (atom 0) (imp (atom 18) bot)) (atom 17)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))
         (atom 18))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (atom 0),
       (imp (atom 18) bot),
       (imp (atom 17) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot),
       (atom 0)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 7),
       (imp (atom 20) bot),
       (atom 0),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 20) bot),
       (atom 0),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (atom 0),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot),
       (atom 0)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 7),
       (imp (atom 18) bot),
       (imp (atom 20) bot),
       (imp (atom 15) bot),
       (atom 0),
       (imp (atom 17) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 9 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 0) (disj (atom 2) (atom 18))) (imp (disj (atom 2) (atom 18)) (atom 0))),
       (atom 0),
       (imp (atom 18) bot)]
      (atom 2) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.absurd (.head _))))))

theorem menu_2 :
    valid
      [(imp (atom 18) bot),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))
         (atom 18))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use
    (.head _))))

theorem menu_3 :
    valid
      [(conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (atom 0),
       (imp (atom 18) bot),
       (imp (atom 17) bot)]
      (atom 2) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))

theorem menu_4 :
    valid
      [(imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (atom 0),
       (imp (atom 18) bot),
       (imp (atom 17) bot)]
      (atom 2) :=
  (.step (.head _) (.tail _ (.head _)) (.cases_on_or (.head _) (.cases_on_or (.head _) (.use
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.absurd (.head _))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (atom 7),
       (imp (atom 15) bot)]
      (atom 2) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.use (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 7) (disj (atom 2) (conj (atom 20) (atom 15)))) (imp (disj (atom 2) (conj (atom
         20) (atom 15))) (atom 7))),
       (atom 7),
       (imp (atom 20) bot)]
      (atom 2) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.use (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd (.head _)))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (atom 0),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))
         (atom 18))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))

theorem menu_8 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (conj (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))) (imp (disj (disj
         (atom 2) (atom 18)) (conj (atom 3) (atom 17))) (atom 0))),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))
         (atom 18))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))

theorem menu_9 :
    valid
      [(conj (imp (atom 7) (disj (disj (atom 2) (atom 3)) (conj (atom 20) (atom 15)))) (imp (disj (disj
         (atom 2) (atom 3)) (conj (atom 20) (atom 15))) (atom 7))),
       (imp (atom 0) (disj (disj (atom 2) (atom 18)) (conj (atom 3) (atom 17)))),
       (conj (conj (conj (imp (atom 20) bot) (atom 7)) (conj (imp (atom 2) bot) (imp (atom 3) bot)))
         (atom 18))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))

end Tests.Persistence.ChildAtTheWell
