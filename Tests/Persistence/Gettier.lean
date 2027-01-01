module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Gettier (006)

Brown really is in Barcelona. Smith sees an apparently owned rental and a true report. Errors
below preserve the relevant cue but falsify both disjuncts. Two neighborhoods and two candidate
routes are compared.

 2  c  car route used
 3  d  distant report error
 5  f  nearby car error
10  k  distant car error
13  n  nearby report error
17  r  report route used
19  t  report trusted
-/

namespace Tests.Persistence.Gettier

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 51 -/

theorem stage_1 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 17) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 17) bot)]
      (disj (imp (atom 5) bot) (conj (atom 19) (imp (atom 13) bot))) :=
  (.take_right (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem stage_5 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (conj (atom 2) (atom 17))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.take_right
    (.both (.use (.tail _ (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))

theorem stage_6 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (conj (atom 2) (atom 17))]
      (disj (imp (atom 5) bot) (conj (atom 19) (imp (atom 13) bot))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.take_right (.both (.use (.head _)) (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))

theorem stage_7 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (conj (atom 2) (atom 17))]
      (conj (imp (atom 2) (imp (atom 5) bot)) (imp (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_8 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 2) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.absurd (.head _))) (.take_right (.both (.use (.head _)) (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

theorem stage_9 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 2) bot)]
      (conj (imp (atom 2) (imp (atom 5) bot)) (imp (atom 17) (imp (atom 13) bot))) :=
  (.both (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.use (.head _))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem stage_10 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 2) bot)]
      (conj (imp (atom 2) (conj (imp (atom 5) bot) (imp (atom 10) bot))) (imp (atom 17) (conj (imp
      (atom 13) bot) (imp (atom 3) bot)))) :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_11 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 2) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.absurd (.head _))) (.take_right (.both (.use (.head _)) (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))

theorem stage_12 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 2) bot)]
      (conj (imp (atom 2) (conj (imp (atom 5) bot) (imp (atom 10) bot))) (imp (atom 17) (conj (imp
      (atom 13) bot) (imp (atom 3) bot)))) :=
  (.both (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.use (.head _)))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.use (.head _)))))) (.intro_imp (.both (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))

theorem stage_13 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (imp (atom 2) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (imp (atom 2) bot)]
      (conj (imp (atom 2) (conj (imp (atom 5) bot) (imp (atom 10) bot))) (imp (atom 17) (conj (imp
      (atom 13) bot) (imp (atom 3) bot)))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_15 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (imp (atom 2) bot)]
      (conj (imp (atom 2) (imp (atom 5) bot)) (imp (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_16 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (conj (atom 2) (atom 17))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_17 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (conj (atom 2) (atom 17))]
      (conj (imp (atom 2) (imp (atom 5) bot)) (imp (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_18 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (imp (atom 5) bot),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (conj (atom 2) (atom 17))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.take_left
    (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem stage_19 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (imp (atom 5) bot),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _
    (.head _))))))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))

theorem stage_20 :
    ¬valid
      [(disj (atom 2) (atom 17))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(imp (atom 17) (atom 19)),
       (imp (atom 5) bot),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (conj (conj (atom 2) (imp (atom 17) bot)) (conj (atom 19) (conj (atom 5) (imp (atom 13) bot))))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (conj (conj (atom 2) (atom 17)) (conj (conj (atom 5) (imp (atom 13) bot)) (atom 3)))]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (imp (atom 5) bot),
       (atom 3),
       (imp (atom 13) bot)]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 5) bot),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (conj (conj (atom 2) (imp (atom 17) bot)) (conj (atom 19) (conj (atom 5) (imp (atom 13) bot))))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (conj (conj (atom 2) (atom 17)) (conj (conj (atom 5) (imp (atom 13) bot)) (atom 3)))]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_29 :
    valid
      [(imp (atom 13) bot),
       (conj (atom 2) (atom 17))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.head _))) (.use (.tail _
    (.tail _ (.head _)))))))

theorem stage_30 :
    ¬valid
      []
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (conj (atom 2) (imp (atom 17) bot)) (conj (atom 19) (conj (atom 5) (imp (atom 13) bot))))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_32 :
    ¬valid
      [(conj (conj (atom 2) (atom 17)) (conj (conj (atom 5) (imp (atom 13) bot)) (atom 3)))]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(imp (atom 13) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 17) (atom 19)),
       (disj (atom 2) (atom 17)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(imp (atom 17) (atom 19))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 17) (atom 19)),
       (conj (conj (atom 2) (imp (atom 17) bot)) (conj (atom 19) (conj (atom 5) (imp (atom 13) bot))))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 17) (atom 19)),
       (conj (conj (atom 2) (atom 17)) (conj (conj (atom 5) (imp (atom 13) bot)) (atom 3)))]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 17) (atom 19)),
       (disj (atom 2) (atom 17)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot)]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(imp (atom 17) (atom 19)),
       (disj (atom 2) (atom 17)),
       (imp (atom 5) bot),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.tail _ (.head _)) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _
    (.tail _ (.head _))))))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))

theorem stage_41 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 5) bot),
       (atom 3),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head
    _)))))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))

theorem stage_42 :
    ¬valid
      [(imp (atom 17) (atom 19)),
       (disj (atom 2) (atom 17)),
       (imp (atom 5) bot),
       (atom 3),
       (imp (atom 13) bot)]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot)]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19)]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 17) bot)]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (conj (atom 2) (atom 17))]
      bot :=
  counter [0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (atom 3),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 2) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (imp (atom 13) bot),
       (atom 19),
       (imp (atom 2) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (imp (atom 2) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_50 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (atom 5),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (conj (atom 2) (atom 17))]
      bot :=
  counter [0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 17) (atom 19)),
       (imp (atom 5) bot),
       (imp (atom 3) bot),
       (atom 13),
       (atom 19),
       (conj (atom 2) (atom 17))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

/- Assumption menu certificates · 5 -/

theorem menu_1 :
    valid
      [(imp (atom 13) bot),
       (conj (atom 2) (atom 17))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.head _))) (.use (.tail _
    (.tail _ (.head _)))))))

theorem menu_2 :
    valid
      [(imp (atom 5) bot),
       (conj (atom 2) (atom 17))]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.unpack (.tail _ (.head _)) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head
    _)))))))

theorem menu_3 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 13) bot),
       (imp (atom 2) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head
    _))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head _)))))))

theorem menu_4 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 5) bot),
       (imp (atom 17) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))))

theorem menu_5 :
    valid
      [(disj (atom 2) (atom 17)),
       (imp (atom 5) bot),
       (imp (atom 13) bot)]
      (disj (conj (atom 2) (imp (atom 5) bot)) (conj (atom 17) (imp (atom 13) bot))) :=
  (.cases_on_or (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head
    _)))))) (.take_right (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.head _))))))))

end Tests.Persistence.Gettier
