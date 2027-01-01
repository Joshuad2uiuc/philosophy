module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Counterparts (051)

One target world contains two equally eligible twins L and R. Selection varies with policy. The
test ignores other worlds and nested possibilities.

 0  a  L is red
 1  b  L is tall
 2  c  R is red
 3  d  R is tall
 4  e  L is linked
 5  f  R is linked
-/

namespace Tests.Persistence.Counterparts

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 31 -/

theorem stage_1 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (imp (conj (atom 4) (atom 5)) bot)]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.take_left (.both
    (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.use (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.absurd (.head _))))) (.unpack (.head _) (.take_right (.both (.use
    (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _
    (.head _)))))))))))

theorem stage_2 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3)))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_3 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_4 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_5 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.tail _ (.head _))))))) (.unpack (.head _) (.take_right (.both (.use (.head _))
    (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.head
    _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.head _))))))) (.unpack (.head _)
    (.take_right (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.tail _ (.head _)))))))))))))

theorem stage_6 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) :=
  counter [7, 7, 7, 0, 7, 7] rfl

theorem stage_7 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (atom 1) (atom 3))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.tail _ (.head _))))))) (.unpack (.head _) (.take_right (.both (.use (.head _))
    (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.head
    _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.head _))))))) (.unpack (.head _)
    (.take_right (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.tail _ (.head _)))))))))))))

theorem stage_8 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (atom 1) (atom 3))]
      (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) :=
  counter [7, 0, 7, 7, 7, 7] rfl

theorem stage_9 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.tail _ (.head _)))))))
    (.unpack (.head _) (.take_right (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail
    _ (.head _))))) (.use (.tail _ (.head _)))))))))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _
    (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.both
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))))
    (.unpack (.head _) (.take_right (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.use (.tail _ (.head _))))))))))

theorem stage_10 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_11 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (conj (atom 2) (atom 3)) :=
  (.both (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _)
    (.use (.tail _ (.head _))))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _
    (.head _)) (.use (.head _)))) (.unpack (.head _) (.use (.tail _ (.head _))))))

theorem stage_12 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2)),
       (imp (atom 3) (atom 1))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_13 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2)),
       (imp (atom 3) (atom 1))]
      (conj (atom 2) (atom 3)) :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_14 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 2) (atom 0)),
       (imp (atom 3) (atom 1))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.use (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.take_left (.both (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.tail _ (.head _)) (.take_left (.both (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.both (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))))))

theorem stage_15 :
    valid
      [(imp (conj (atom 4) (atom 5)) bot),
       (disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3)))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.curry_rule (.head _) (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.head _) (.take_left (.both
    (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.use (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))) (.unpack (.head _)
    (.take_right (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.tail _ (.head _)))))))))))

theorem stage_16 :
    ¬valid
      [(imp (conj (atom 4) (atom 5)) bot)]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  counter [0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(imp (conj (atom 4) (atom 5)) bot),
       (conj (conj (atom 4) (atom 5)) (disj (conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2)
         bot) (atom 3))) (conj (conj (imp (atom 0) bot) (atom 1)) (conj (atom 2) (imp (atom 3)
         bot)))))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))))

theorem stage_18 :
    valid
      [(imp (conj (atom 4) (atom 5)) bot),
       (conj (atom 4) (atom 5))]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_19 :
    ¬valid
      [(imp (conj (atom 4) (atom 5)) bot),
       (disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3)))]
      bot :=
  counter [7, 7, 0, 0, 7, 0] rfl

theorem stage_20 :
    ¬valid
      []
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  counter [0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (conj (atom 4) (atom 5)) (disj (conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2)
         bot) (atom 3))) (conj (conj (imp (atom 0) bot) (atom 1)) (conj (atom 2) (imp (atom 3)
         bot)))))]
      bot :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_22 :
    ¬valid
      [(conj (atom 4) (atom 5))]
      bot :=
  counter [0, 0, 0, 0, 7, 7] rfl

theorem stage_23 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3)))]
      bot :=
  counter [7, 7, 0, 0, 7, 0] rfl

theorem stage_24 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (imp (conj (atom 4) (atom 5)) bot)]
      bot :=
  counter [7, 7, 0, 0, 7, 0] rfl

theorem stage_25 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5))]
      bot :=
  counter [7, 7, 0, 0, 7, 7] rfl

theorem stage_26 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2))]
      bot :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_27 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 7, 7, 0, 7, 7] rfl

theorem stage_28 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (imp (atom 1) (atom 3))]
      bot :=
  counter [7, 0, 7, 7, 7, 7] rfl

theorem stage_29 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      bot :=
  counter [0, 0, 7, 7, 7, 7] rfl

theorem stage_30 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 0) (atom 2)),
       (imp (atom 3) (atom 1))]
      bot :=
  counter [0, 7, 7, 0, 7, 7] rfl

theorem stage_31 :
    ¬valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (atom 4) (atom 5)),
       (imp (atom 2) (atom 0)),
       (imp (atom 3) (atom 1))]
      bot :=
  counter [7, 7, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.tail _ (.head _))))))) (.unpack
    (.head _) (.take_right (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.tail _ (.head _)))))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _))
    (.take_right (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.both (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))) (.unpack
    (.head _) (.take_right (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.tail _ (.head _))))))))))

theorem menu_2 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _)
    (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.tail _ (.head _))))))) (.unpack (.head _) (.take_right (.both (.use (.head _)) (.both
    (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.head _)))))))))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.tail _ (.head _))))))) (.unpack (.head _) (.take_right (.both (.use
    (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.tail _ (.head
    _)))))))))))))

theorem menu_3 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (imp (atom 2) (atom 0)),
       (imp (atom 3) (atom 1))]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.cases_on_or (.head _) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.head _))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.take_left (.both (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.head _) (.take_left (.both (.use (.head _)) (.both (.use (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.tail _ (.head _))))))) (.unpack (.head _) (.take_right
    (.both (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.use (.tail _ (.head _)))))))))))

theorem menu_4 :
    valid
      [(disj (conj (atom 4) (atom 0)) (conj (atom 5) (atom 2))),
       (disj (conj (atom 4) (atom 1)) (conj (atom 5) (atom 3))),
       (imp (conj (atom 4) (atom 5)) bot)]
      (disj (conj (atom 4) (conj (atom 0) (atom 1))) (conj (atom 5) (conj (atom 2) (atom 3)))) :=
  (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.take_left (.both
    (.use (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.use (.tail _ (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.absurd (.head _))))) (.unpack (.head _) (.take_right (.both (.use
    (.head _)) (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _
    (.head _)))))))))))

end Tests.Persistence.Counterparts
