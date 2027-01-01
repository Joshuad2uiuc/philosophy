module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ProblemOfEvil (003)

A and B are feasible preventions of one suffering. Each may lose either of two stipulated greater
goods. A third prevention C preserves both but may introduce equally serious suffering. Other
costs are held fixed.

 0  a  A loses first good
 1  b  A loses second
 2  c  B loses first
 3  d  B loses second
 5  f  C feasible
 7  h  C carries rival suffering
13  n  rival suffering newly introduced
-/

namespace Tests.Persistence.ProblemOfEvil

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 56 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  (.both (.both (.use (.tail _ (.head _))) (.use (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.both (.step (.tail _ (.head _)) (.head _) (.absurd (.head _))) (.step (.tail _ (.head _))
    (.head _) (.absurd (.head _))))))

theorem stage_5 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (atom 7)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (atom 7)]
      (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (atom 7),
       (atom 13)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (atom 7),
       (atom 13)]
      (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  (.both (.both (.use (.tail _ (.head _))) (.use (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))

theorem stage_11 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (atom 7),
       (atom 13)]
      (conj (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (atom 7),
       (atom 13)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_13 :
    valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (atom 7),
       (atom 13)]
      (conj (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _))))) (.intro_imp (.both
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))

theorem stage_14 :
    valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (atom 7)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_15 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (atom 7)]
      (conj (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  counter [7, 0, 7, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (imp (atom 7) bot)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_17 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (imp (atom 7) bot)]
      (conj (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  counter [7, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (imp (atom 7) bot)]
      (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  counter [7, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (imp (atom 7) bot)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_20 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (imp (atom 7) bot)]
      (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 5) (conj (atom 7)
      (atom 13)))) :=
  counter [7, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(disj (atom 0) (atom 1)),
       (imp (atom 5) bot),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_22 :
    ¬valid
      [(disj (atom 0) (atom 1))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (atom 3)))]
      bot :=
  counter [7, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (conj (atom 5) (conj (atom 7) (imp (atom 13) bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (imp (atom 5) bot),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (imp (atom 1) bot) (atom 2))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(disj (atom 0) (atom 1)),
       (imp (atom 13) (atom 7)),
       (imp (atom 5) bot),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_28 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (imp (atom 13) (atom 7))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 5) bot),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 7, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (imp (atom 13) (atom 7)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (atom 3)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (imp (atom 13) (atom 7)),
       (conj (atom 5) (conj (atom 7) (imp (atom 13) bot)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (imp (atom 13) (atom 7)),
       (imp (atom 5) bot),
       (conj (imp (atom 1) bot) (atom 2))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use
    (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))))))

theorem stage_34 :
    ¬valid
      []
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (atom 3)))]
      bot :=
  counter [7, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 5) (conj (atom 7) (imp (atom 13) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2))]
      bot :=
  counter [7, 0, 7, 7] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 13) (atom 7)),
       (imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 13) (atom 7))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 7, 7, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(imp (atom 13) (atom 7)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (atom 3)))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 13) (atom 7)),
       (conj (atom 5) (conj (atom 7) (imp (atom 13) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 13) (atom 7)),
       (imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    valid
      [(imp (atom 13) (atom 7)),
       (imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_45 :
    valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head
    _)))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.head _)) (.head _) (.absurd (.head _)))))

theorem stage_46 :
    ¬valid
      [(imp (atom 13) (atom 7)),
       (imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(imp (atom 5) bot),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (atom 7)]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (atom 7),
       (atom 13)]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_53 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (atom 7),
       (atom 13)]
      bot :=
  counter [7, 0, 7, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_54 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (atom 7)]
      bot :=
  counter [7, 0, 7, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(atom 5),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (imp (atom 7) bot)]
      bot :=
  counter [7, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (imp (atom 13) (atom 7)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2)),
       (imp (atom 7) bot)]
      bot :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.both (.use
    (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))))))

theorem menu_2 :
    valid
      [(imp (atom 13) (atom 7)),
       (imp (atom 7) bot),
       (atom 13)]
      bot :=
  (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))))

theorem menu_3 :
    valid
      [(disj (atom 0) (atom 1)),
       (conj (imp (atom 1) bot) (atom 2))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.take_left (.both
    (.use (.head _)) (.use (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.head _)
    (.absurd (.head _)))))

end Tests.Persistence.ProblemOfEvil
