module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Existence (021)

Here sees remote worlds U and V and may see itself. All worlds see U. U sees only itself and
possibly V. Two bearers share a fixed profile and an outsider can always be present. Positivity at
every world means satisfaction by the first bearer at U, irrespective of presence. Only the
separate presence test is enumerated.

 0  a  first present at U
 1  b  second present at U
 2  c  first present at V
 3  d  second present at V
 4  e  first present here
 5  f  second present here
 6  g  profile has an actual match at every world accessible from here
12  m  one bearer present in both remote worlds
18  s  here sees itself
23  x  U also sees V
-/

namespace Tests.Persistence.Existence

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 42 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6)]
      (disj (atom 4) (atom 5)) :=
  counter [0, 7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0)]
      (disj (atom 4) (atom 5)) :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot)]
      (disj (atom 4) (atom 5)) :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18)]
      (disj (atom 4) (atom 5)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18)]
      (atom 12) :=
  counter [7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot))]
      (disj (atom 4) (atom 5)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot))]
      (atom 12) :=
  counter [7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 2) bot)]
      (disj (atom 4) (atom 5)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 2) bot)]
      (atom 12) :=
  counter [7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 2) bot)]
      (conj (disj (atom 4) (atom 5)) (imp (atom 12) bot)) :=
  (.both (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 2) bot)]
      (disj (atom 4) (atom 5)) :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 2) bot)]
      (conj (disj (atom 4) (atom 5)) (imp (atom 12) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot))]
      (disj (atom 4) (atom 5)) :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot))]
      (conj (disj (atom 4) (atom 5)) (imp (atom 12) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot))]
      (atom 12) :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 0) (atom 2))]
      (disj (atom 4) (atom 5)) :=
  counter [7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 0) (atom 2))]
      (atom 12) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))

theorem stage_18 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 0) (atom 2))]
      (conj (atom 12) (imp (atom 18) (disj (atom 4) (atom 5)))) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head
    _)))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 0) (atom 2))]
      (disj (atom 4) (atom 5)) :=
  counter [7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 0) (atom 2))]
      (conj (atom 12) (imp (atom 18) (disj (atom 4) (atom 5)))) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.use (.head _))))))))

theorem stage_21 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 18)]
      (disj (atom 4) (atom 5)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6)))]
      (disj (atom 4) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 18)]
      (disj (atom 4) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (atom 6) (imp (atom 12) bot))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (conj (atom 18) (atom 6)) (imp (disj (atom 4) (atom 5)) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _)))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 18)]
      bot :=
  counter [0, 7, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12)))]
      (disj (atom 4) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(atom 6),
       (atom 18)]
      (disj (atom 4) (atom 5)) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (conj (atom 6) (imp (atom 12) bot))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (conj (conj (atom 18) (atom 6)) (imp (disj (atom 4) (atom 5)) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail
    _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _)))))))))))

theorem stage_31 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (atom 6),
       (atom 18)]
      (disj (atom 4) (atom 5)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.use (.head _))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (atom 6),
       (atom 18)]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6)]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (atom 18),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (imp (atom 23) bot),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 0) (atom 2))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (imp (atom 12) (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))) (imp (disj (conj
         (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (atom 12))),
       (atom 6),
       (atom 0),
       (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)),
       (imp (atom 0) (atom 2))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(atom 0),
       (imp (atom 2) bot),
       (imp (atom 0) (atom 2))]
      bot :=
  (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))))

theorem menu_2 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (atom 6),
       (atom 18)]
      (disj (atom 4) (atom 5)) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.use (.head _))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 6) (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) (imp (atom 18)
         (disj (atom 4) (atom 5))))) (imp (conj (conj (disj (atom 0) (atom 1)) (disj (atom 2)
         (atom 3))) (imp (atom 18) (disj (atom 4) (atom 5)))) (atom 6))),
       (conj (conj (atom 18) (atom 6)) (imp (disj (atom 4) (atom 5)) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _)))))))))))

end Tests.Persistence.Existence
