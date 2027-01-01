module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Knowability (010)

Lamp on at actuality X and at Y, off at Z. One incumbent previously ignorant at X, previously
expert at Y. New observer now considers X plus any marked alternatives. Knowledge means truth
throughout this list. The incumbent may learn or forget.

 4  e  the incumbent knows it now at Y
 6  g  new observer counted in current report
10  k  new observer knows it at Y
23  x  the incumbent knows the lamp is on now at X
24  y  Y retained
25  z  Z retained
-/

namespace Tests.Persistence.Knowability

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (atom 4)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_3 :
    valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (atom 4),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  (.both (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))) (.both
    (.intro_imp (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))) (.intro_imp (.both
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.head _)) (.use (.head _)))) (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.head _)) (.use (.head _)))))))))

theorem stage_4 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (atom 4),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot),
       (imp (atom 25) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot),
       (imp (atom 25) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.tail _ (.tail _
    (.head _))))))

theorem stage_9 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 25) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 25) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_11 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_13 :
    valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  (.both (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.tail _ (.head _)))) (.both
    (.intro_imp (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))) (.intro_imp (.both
    (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.tail _ (.head _)) (.use (.head _)))))))))

theorem stage_14 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_15 :
    ¬valid
      [(imp (atom 6) bot),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(imp (atom 6) bot),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_17 :
    ¬valid
      [(imp (atom 6) bot),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_18 :
    valid
      [(imp (atom 6) bot),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))

theorem stage_19 :
    ¬valid
      [(atom 6),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_20 :
    valid
      [(atom 6),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      (conj (imp (atom 25) bot) (imp (atom 24) bot)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))

theorem stage_21 :
    valid
      [(imp (atom 25) bot),
       (imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  (.both (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _))))) (.both (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _)))) (.intro_imp (.both (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use
    (.head _)))) (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.use (.head _)))))))))

theorem stage_22 :
    ¬valid
      [(imp (atom 25) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 25) bot),
       (conj (conj (conj (atom 24) (imp (atom 25) bot)) (conj (imp (atom 23) bot) (atom 4))) (imp (atom
         6) bot))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 25) bot),
       (conj (conj (conj (imp (atom 24) bot) (imp (atom 25) bot)) (atom 23)) (atom 6))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 25) bot),
       (imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(imp (atom 25) bot),
       (imp (atom 6) bot),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  (.both (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _))))) (.both (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _)))) (.intro_imp (.both (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.use (.head _)))) (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.use (.head _)))))))))

theorem stage_28 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 25) bot),
       (imp (atom 6) bot),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  (.both (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))) (.both
    (.intro_imp (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))) (.intro_imp (.both
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.use (.head _)))) (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.use (.head _)))))))))

theorem stage_31 :
    ¬valid
      []
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (conj (conj (atom 24) (imp (atom 25) bot)) (conj (imp (atom 23) bot) (atom 4))) (imp (atom
         6) bot))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (conj (conj (imp (atom 24) bot) (imp (atom 25) bot)) (atom 23)) (atom 6))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (atom 4)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (atom 4),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (atom 4),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 24) bot),
       (imp (atom 25) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (atom 4),
       (imp (atom 25) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(atom 6),
       (imp (atom 23) bot),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 6) bot),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(imp (atom 6) bot),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(atom 6),
       (atom 23),
       (imp (atom 4) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

/- Assumption menu certificates · 2 -/

theorem menu_1 :
    valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (imp (atom 24) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  (.both (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))) (.both
    (.intro_imp (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))) (.intro_imp (.both
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.use (.head _)))) (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.use (.head _)))))))))

theorem menu_2 :
    valid
      [(imp (atom 6) bot),
       (imp (atom 23) bot),
       (imp (atom 25) bot),
       (imp (atom 4) bot)]
      (conj (conj (imp (atom 25) bot) (imp (atom 23) bot)) (conj (imp (atom 6) (atom 25)) (imp
      (atom 24) (conj (imp (atom 4) bot) (imp (atom 6) (imp (atom 10) bot)))))) :=
  (.both (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))) (.both
    (.intro_imp (.step (.tail _ (.head _)) (.head _) (.absurd (.head _)))) (.intro_imp (.both
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.use (.head _)))))))))

end Tests.Persistence.Knowability
