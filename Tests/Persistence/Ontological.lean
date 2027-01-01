module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Ontological (001)

Two connected worlds with chosen God-like witnesses. E abbreviates ∃y Q(y). Only truth at the
witnesses is tested. An additional unselected individual may realize E or distinguish a guard.

 0  a  E here
 1  b  E there
 2  c  H at this witness
 3  d  H at that witness
 6  g  the range admits G(x) and E conjoined
 7  h  the range admits H(x) and E conjoined
11  l  the range admits the bare lift of E
17  r  H itself is admitted
-/

namespace Tests.Persistence.Ontological

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 46 -/

theorem stage_1 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0)))))]
      (atom 1) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot)]
      (atom 1) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7)]
      (atom 1) :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17)]
      (atom 1) :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17),
       (atom 2)]
      (atom 1) :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.head _) (.use (.tail _ (.head _)))))))))))))

theorem stage_6 :
    valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17),
       (atom 2)]
      (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) :=
  (.both (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.head _) (.use (.tail _ (.head _)))))))))))))) (.intro_imp (.use
    (.tail _ (.head _)))))

theorem stage_7 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17),
       (atom 2)]
      (atom 1) :=
  counter [0, 0, 7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17),
       (atom 2)]
      (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) :=
  (.both (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.head _) (.use
    (.tail _ (.head _)))))))))))))) (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.head _) (.use (.tail _ (.head _))))))))))))))

theorem stage_9 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 2)]
      (atom 1) :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 2)]
      (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) :=
  counter [0, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot))]
      (atom 1) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot))]
      (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (imp (atom 11) bot) (atom 6)),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot))]
      (atom 1) :=
  counter [0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (imp (atom 11) bot) (atom 6)),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot))]
      (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use
    (.head _))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))))

theorem stage_15 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (imp (atom 11) bot) (atom 6)),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (disj (atom 0) (atom 1))]
      (atom 1) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.use (.head
    _))))))

theorem stage_16 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (atom 0),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6))]
      (atom 1) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))

theorem stage_17 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0)))))]
      (atom 1) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(atom 0),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6))]
      (atom 1) :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (conj (atom 7) (atom 17)) (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (atom 0)
         (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.unpack (.head _) (.use (.tail _ (.head _)))))) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.use
    (.tail _ (.head _)))))) (.use (.head _))))))))))))))))))

theorem stage_21 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (atom 0),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (imp (atom 11) bot) (atom 6)),
       (disj (atom 0) (atom 1))]
      (atom 1) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.use (.head _))))))

theorem stage_23 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0)))))]
      (atom 1) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 11) bot) (atom 6)),
       (disj (atom 0) (atom 1))]
      (atom 1) :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (conj (atom 7) (atom 17)) (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (atom 0)
         (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _)) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.head _))) (.head _) (.unpack (.head _) (.use (.tail _ (.head _)))))) (.nested
    (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.unpack (.head _) (.use (.tail _ (.head _)))))) (.use (.head _))))))))))))))))))

theorem stage_27 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (imp (atom 11) bot) (atom 6)),
       (disj (atom 0) (atom 1))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6)),
       (disj (atom 0) (atom 1))]
      (atom 1) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _))) (.use (.head _))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 2) bot) (imp (atom 3) bot))]
      (atom 1) :=
  counter [0, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6)),
       (disj (atom 0) (atom 1))]
      (atom 1) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.use (.head _))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (conj (conj (atom 7) (atom 17)) (conj (conj (imp (atom 2) bot) (imp (atom 3) bot)) (conj (atom 0)
         (imp (atom 1) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6)),
       (disj (atom 0) (atom 1))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (atom 0),
       (conj (imp (atom 11) bot) (atom 6))]
      (atom 1) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _))))))

theorem stage_35 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 11) bot) (atom 6))]
      (atom 1) :=
  counter [7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (atom 0),
       (conj (imp (atom 11) bot) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0)))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(atom 0),
       (imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17),
       (atom 2)]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 17),
       (atom 2)]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (atom 2)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (imp (atom 11) bot),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (imp (atom 11) bot) (atom 6)),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 11) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (imp (atom 11) bot) (atom 6)),
       (atom 7),
       (conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (disj (atom 0) (atom 1))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 10 -/

theorem menu_1 :
    valid
      [(imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (atom 7),
       (atom 2),
       (disj (atom 0) (atom 1))]
      (atom 1) :=
  (.step (.head _) (.tail _ (.head _)) (.unpack (.head _) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.head _)) (.head _) (.unpack (.head _) (.use (.tail _ (.head _))))) (.use (.head _)))))))

theorem menu_2 :
    valid
      [(imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6)),
       (disj (atom 0) (atom 1))]
      (atom 1) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))) (.use (.head _))))))

theorem menu_3 :
    valid
      [(imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 11) bot) (atom 6)),
       (conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (disj (atom 0) (atom 1)),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))))

theorem menu_6 :
    valid
      [(imp (atom 17) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.unpack (.head _) (.use (.tail _ (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.use (.tail _ (.head
    _)))))) (.use (.head _))))))))))))))))))

theorem menu_7 :
    valid
      [(atom 0),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (atom 7),
       (atom 2)]
      (atom 1) :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.head _) (.use (.tail _ (.head _)))))))))

theorem menu_8 :
    valid
      [(atom 0),
       (imp (atom 7) (conj (imp (conj (atom 2) (atom 0)) (conj (atom 3) (atom 1))) (imp (conj (atom 3)
         (atom 1)) (conj (atom 2) (atom 0))))),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _))))))))))))))))))

theorem menu_9 :
    valid
      [(atom 0),
       (imp (atom 6) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (atom 11) bot) (atom 6))]
      (atom 1) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))))

theorem menu_10 :
    valid
      [(atom 0),
       (conj (imp (atom 2) bot) (imp (atom 3) bot)),
       (conj (conj (atom 7) (atom 17)) (conj (atom 2) (imp (conj (imp (atom 0) (atom 1)) (imp (atom 1)
         (atom 0))) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))))

end Tests.Persistence.Ontological
