module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ShipOfTheseus (064)

Two counterfactual orders share distinct old and new endpoint identities. Each mixed layout can
bear either endpoint label or an outside identity that may differ by route. The two middle stages
never coexist. Equality here is strict, with no claim about partial sameness.

 0  a  left-first middle is old
 1  b  left-first middle is new
 2  c  right-first middle is old
 3  d  right-first middle is new
 4  e  the middle stages have equal identities
 5  f  left slot removed under continuous service
 6  g  right slot removed under continuous service
-/

namespace Tests.Persistence.ShipOfTheseus

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 48 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0, 7] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (atom 5) (atom 6))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_3 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (atom 5) (atom 6))]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3))
      (imp (atom 3) (atom 1)))) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))) (.intro_imp (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _)))))))) (.both (.intro_imp (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))

theorem stage_4 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_left (.both (.use (.head _))
    (.use (.tail _ (.head _))))))))))))

theorem stage_5 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1) (atom 3))
      (imp (atom 3) (atom 1)))) :=
  (.both (.both (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _)))))) (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.absurd (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.use (.head _)))))))))

theorem stage_6 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      (conj (atom 0) (atom 2)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (disj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (disj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      (conj (atom 0) (atom 2)) :=
  counter [0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.take_left (.both (.use
    (.head _)) (.use (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.take_left (.both (.use (.tail _
    (.head _))) (.use (.head _))))))))))))

theorem stage_10 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      (conj (atom 0) (atom 2)) :=
  (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      (conj (atom 0) (atom 2)) :=
  counter [7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2))),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [7, 0, 0, 7, 0, 7, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2))),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (conj (atom 0) (atom 2)) :=
  counter [7, 0, 0, 7, 0, 7, 0] rfl

theorem stage_15 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2))),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.absurd (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _)))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.absurd (.head _))))))))))))))))

theorem stage_16 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.unpack
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head _)) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.absurd (.head _)))))))))))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.head _)) (.head _)
    (.take_right (.both (.use (.tail _ (.head _))) (.use (.head _)))))))))))))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (conj (atom 0) (atom 2)) :=
  counter [0, 7, 0, 7, 7, 7, 0] rfl

theorem stage_18 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.take_left (.both (.use (.head _)) (.use (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.absurd (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.absurd (.head _)))) (.take_right (.both (.use (.head _)) (.use (.tail
    _ (.head _)))))))))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1)))))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 7, 7, 0, 7] rfl

theorem stage_21 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (conj (atom 4) (conj (atom 5) (atom 6))) (conj (imp (disj (atom 0) (atom 1)) bot) (imp (disj
         (atom 2) (atom 3)) bot)))]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_22 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_23 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(atom 4),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 7, 7, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (conj (conj (atom 4) (conj (atom 5) (atom 6))) (conj (imp (disj (atom 0) (atom 1)) bot) (imp (disj
         (atom 2) (atom 3)) bot)))]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_27 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_28 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.head _)) (.head _) (.absurd (.head _))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.absurd (.head _))))) (.take_right
    (.both (.use (.head _)) (.use (.tail _ (.head _))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 7, 7, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (conj (atom 4) (conj (atom 5) (atom 6))) (conj (imp (disj (atom 0) (atom 1)) bot) (imp (disj
         (atom 2) (atom 3)) bot)))]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_32 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _))))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0] rfl

theorem stage_34 :
    ¬valid
      [(atom 4)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4)]
      bot :=
  counter [0, 0, 0, 0, 7] rfl

theorem stage_36 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (atom 4)]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.take_left (.both (.use (.head _)) (.use (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.absurd (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.absurd (.head _)))) (.take_right (.both (.use (.head _)) (.use (.tail
    _ (.head _)))))))))))))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  counter [0, 7, 7, 0, 0] rfl

theorem stage_38 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (conj (atom 4) (conj (atom 5) (atom 6))) (conj (imp (disj (atom 0) (atom 1)) bot) (imp (disj
         (atom 2) (atom 3)) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))

theorem stage_39 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_40 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (atom 4)]
      bot :=
  counter [7, 0, 7, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (atom 5) (atom 6))]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (conj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      bot :=
  counter [7, 0, 7, 0, 7, 7, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (disj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      bot :=
  counter [7, 0, 7, 0, 7, 7, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (atom 4),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      bot :=
  counter [7, 0, 7, 0, 7, 7, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2))),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2))),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 0, 7, 0, 7, 7, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (imp (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 4)),
       (disj (atom 5) (atom 6)),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      bot :=
  counter [7, 0, 7, 0, 7, 7, 0] rfl

/- Assumption menu certificates · 11 -/

theorem menu_1 :
    valid
      [(conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.take_left (.both (.use (.tail _ (.head _))) (.use (.head
    _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.take_left
    (.both (.use (.head _)) (.use (.tail _ (.head _))))))) (.take_right (.both (.use (.head _))
    (.use (.tail _ (.head _)))))))))

theorem menu_2 :
    valid
      [(conj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_left (.both (.use (.head _)) (.use
    (.tail _ (.head _))))))))))

theorem menu_3 :
    valid
      [(conj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.head _)))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _)))))))))

theorem menu_4 :
    valid
      [(disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2))),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.take_left (.both (.use (.head _)) (.use
    (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.take_left (.both (.use (.tail _ (.head _))) (.use (.head _))))))))))

theorem menu_5 :
    valid
      [(imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 4),
       (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.step (.head _) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.take_left (.both (.use (.tail _ (.head _))) (.use (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _)))))))
    (.take_right (.both (.use (.head _)) (.use (.tail _ (.head _))))))))))))))

theorem menu_6 :
    valid
      [(imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 4),
       (conj (atom 5) (atom 6)),
       (imp (atom 5) (atom 0))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.step (.head _) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_left
    (.both (.use (.head _)) (.use (.tail _ (.head _))))))))))))

theorem menu_7 :
    valid
      [(imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 4),
       (disj (atom 5) (atom 6)),
       (conj (imp (atom 5) (atom 0)) (imp (atom 6) (atom 2)))]
      (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) :=
  (.step (.head _) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.take_left (.both (.use (.head _)) (.use (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.take_left
    (.both (.use (.tail _ (.head _))) (.use (.head _))))))))))))

theorem menu_8 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _))))))))))

theorem menu_9 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (atom 5) (atom 6)),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem menu_10 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (disj (atom 5) (atom 6)),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem menu_11 :
    valid
      [(conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 4) (conj (conj (imp (atom 0) (atom 2)) (imp (atom 2) (atom 0))) (conj (imp (atom 1)
         (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (atom 4) (conj (atom 0) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

end Tests.Persistence.ShipOfTheseus
