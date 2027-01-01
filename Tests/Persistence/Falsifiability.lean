module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Falsifiability (067)

Two tested units and a third later unit. The primary sensor may stick on. The backup observes unit
two and may share the fault. All genuine failures trigger an alarm. Repetition here means two
actual failures under the two tested conditions.

 0  a  first failure
 1  b  second failure
 2  c  later failure
 5  f  primary stuck on
 7  h  backup shares the fault channel
23  x  first alarm
24  y  second alarm
25  z  backup alarm
-/

namespace Tests.Persistence.Falsifiability

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 50 -/

theorem stage_1 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 23)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_4 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 7) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.head _) (.take_left (.take_right (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _)))))))

theorem stage_5 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 7) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_6 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 7) bot),
       (imp (atom 1) (atom 2))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.take_right (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _)))))))

theorem stage_7 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 7) bot),
       (imp (atom 1) (atom 2))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_8 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 7) bot),
       (imp (atom 1) (atom 2))]
      (conj (atom 1) (atom 2)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.cases_on_or (.head _) (.use (.head _)) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.absurd (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.absurd (.head _))))))))

theorem stage_9 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 1) (atom 2))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 1) (atom 2))]
      (conj (atom 1) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_11 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.take_right (.use (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _)) (.absurd (.head
    _)))))))

theorem stage_12 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      (conj (atom 1) (atom 2)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.cases_on_or (.head _) (.use (.head _)) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.tail _ (.head _)) (.absurd (.head _))))))) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.tail _ (.head _)) (.absurd (.head _))))))))

theorem stage_13 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.head _) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.absurd (.head _)))))))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.head _) (.use (.head _)) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _)) (.absurd (.head _))))))))

theorem stage_14 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 25),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.take_right (.use (.head _)))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))

theorem stage_15 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 25),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_16 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (imp (atom 2) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 2) (disj (atom 0) (atom 1)))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 2) (disj (atom 0) (atom 1)))]
      (conj (conj (imp (atom 0) bot) (imp (atom 1) bot)) (imp (atom 2) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _))))))))) (.intro_imp (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail
    _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_23 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 23),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _) (.take_left (.take_left (.use (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.absurd (.head _)))))))

theorem stage_24 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25)))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(atom 23),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (conj (conj (atom 23) (atom 24)) (atom 25)) (conj (conj (imp (atom 0) bot) (imp (atom 1)
         bot)) (imp (atom 2) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_27 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (conj (atom 25) (imp (atom 7) bot)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _)))))))))

theorem stage_28 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 23),
       (imp (atom 5) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 2) (disj (atom 0) (atom 1))),
       (atom 23),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.head _) (.take_left (.take_left
    (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _)))))))

theorem stage_30 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 2) (disj (atom 0) (atom 1)))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 2) (disj (atom 0) (atom 1))),
       (conj (conj (conj (atom 23) (atom 24)) (atom 25)) (conj (conj (imp (atom 0) bot) (imp (atom 1)
         bot)) (imp (atom 2) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_32 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 2) (disj (atom 0) (atom 1))),
       (conj (conj (atom 25) (imp (atom 7) bot)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))

theorem stage_33 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 2) (disj (atom 0) (atom 1))),
       (atom 23),
       (imp (atom 5) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 25),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.take_left (.take_right (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.absurd (.head _)))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25)))]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(atom 25),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (conj (conj (atom 23) (atom 24)) (atom 25)) (conj (conj (imp (atom 0) bot) (imp (atom 1)
         bot)) (imp (atom 2) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_38 :
    valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (conj (atom 25) (imp (atom 7) bot)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.use (.head _)))))))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 25),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 23)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 7) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 7) bot),
       (imp (atom 1) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 1) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (atom 23) (atom 24)),
       (atom 25),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 25),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_48 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (imp (atom 1) (atom 2)),
       (imp (atom 5) bot),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 2) (disj (atom 0) (atom 1)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 6 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 25),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.take_left (.take_right (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.absurd (.head _)))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (conj (atom 25) (imp (atom 7) bot)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.use (.head _)))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (atom 25),
       (imp (atom 7) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.take_left (.take_right (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd
    (.head _)))))))

theorem menu_4 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (atom 23),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.cases_on_or (.head _) (.take_left (.take_left (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.absurd (.head _)))))))

theorem menu_5 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (atom 23) (atom 24)),
       (imp (atom 5) bot)]
      (disj (disj (atom 0) (atom 1)) (atom 2)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.take_left
    (.take_left (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))))))))

theorem menu_6 :
    valid
      [(conj (conj (imp (atom 23) (disj (atom 0) (atom 5))) (imp (disj (atom 0) (atom 5)) (atom 23)))
         (conj (imp (atom 24) (disj (atom 1) (atom 5))) (imp (disj (atom 1) (atom 5)) (atom 24)))),
       (conj (imp (atom 25) (disj (atom 1) (conj (atom 7) (atom 5)))) (imp (disj (atom 1) (conj (atom 7)
         (atom 5))) (atom 25))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (atom 25)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.use (.head _))))))))))))

end Tests.Persistence.Falsifiability
