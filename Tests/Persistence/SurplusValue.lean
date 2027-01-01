module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SurplusValue (098)

Journals remain (21,3,24) and (24,3,30) with no stock. Each wage buys six hours at half a shilling
per hour. Intermediate value exceeds 24 by q in {0,2,3}. The final sale exceeds value by e in
{0,1,3}. Signed excess can be negative.

 1  b  an audit certifies a strict upper bound below three on q
 3  d  spinner works over six productive hours
 6  g  combined productive hours exceed twelve
 7  h  e equals three
11  l  e equals one
12  m  q equals two
19  t  q equals three
20  u  supplier works over six productive hours
-/

namespace Tests.Persistence.SurplusValue

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 74 -/

theorem stage_1 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_2 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_3 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.use (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.take_left (.use (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.nested (.head _) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head
    _)) (.use (.head _))))) (.use (.head _)))))))))))))))))

theorem stage_4 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (disj (atom 20) (imp (atom 20) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.use (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.take_left (.use
    (.head _))) (.take_right (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.head _) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.tail _ (.head
    _)) (.use (.head _))))) (.use (.head _)))))))))))))))))

theorem stage_5 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 12) (imp (atom 12) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_6 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 11) bot) bot) (atom 11)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2] rfl

theorem stage_7 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot))]
      (imp (imp (conj (atom 6) (disj (atom 20) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _))
    (.two_rules (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _
    (.head _)) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_8 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (atom 3) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested
    (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _
    (.head _)) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_9 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.use (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.take_right (.nested (.head _) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.use (.head
    _))))) (.use (.head _)))))))))))))))

theorem stage_10 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 7) bot),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 7) bot),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (imp (atom 6) (atom 3)) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 7) bot),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      (atom 3) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.head _) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head
    _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_13 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 7) bot),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      (imp (atom 6) (atom 3)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.head _) (.use (.head _)))))
    (.use (.head _)))))))))))))

theorem stage_14 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      (imp (atom 6) (atom 3)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.head _) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.use (.head
    _))))) (.use (.head _))))))))))))

theorem stage_16 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 12) bot)]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 12) bot)]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 12) bot)]
      (imp (disj (atom 20) (atom 3)) (atom 6)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_20 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot))]
      (imp (disj (atom 20) (atom 3)) (atom 6)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_23 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (disj (atom 20) (imp (atom 20) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.take_left
    (.use (.head _))) (.take_right (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.head _) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))) (.use (.head
    _)))))))))))))))

theorem stage_24 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.take_left (.use (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.take_left (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.take_right (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))
    (.use (.head _))))))))))))))))

theorem stage_25 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_26 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 12) (imp (atom 12) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_27 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 11) bot) bot) (atom 11)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2] rfl

theorem stage_28 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot))]
      (imp (imp (imp (atom 6) (disj (atom 20) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.two_rules (.tail _ (.tail _ (.head _))) (.take_left (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.head _)
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))))))) (.use (.head
    _)))))))))

theorem stage_29 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot)]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot)]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_31 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 20) (imp (atom 20) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.take_left (.use (.head _)))
    (.take_right (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.head _) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))) (.use
    (.head _))))))))))))))))

theorem stage_32 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.take_left (.use (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.take_left (.use (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.take_right (.nested (.head _) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))))))))

theorem stage_33 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_34 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 12) (imp (atom 12) bot))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_35 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 11) bot) bot) (atom 11)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20))]
      (imp (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2] rfl

theorem stage_36 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot)]
      (imp (imp (imp (atom 6) (disj (atom 20) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.intro_imp
    (.two_rules (.tail _ (.head _)) (.take_left (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested
    (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))))))))) (.use (.head
    _)))))))))))

theorem stage_37 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot)]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_38 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 20) (imp (atom 20) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.take_left (.use (.head _))) (.take_right (.nested (.tail _ (.tail _
    (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _)))))) (.use (.head _))))))))))))))))

theorem stage_39 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.take_left (.use (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.take_left (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.take_right (.nested
    (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.use (.head
    _)))))))))))))))))

theorem stage_40 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_41 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 12) (imp (atom 12) bot))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6] rfl

theorem stage_42 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 11) bot) bot) (atom 11)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19)),
       (imp (imp (imp (atom 20) bot) bot) (atom 20))]
      (conj (atom 6) (disj (atom 20) (atom 3))) :=
  counter [0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2] rfl

theorem stage_43 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot)]
      (imp (imp (conj (atom 6) (disj (atom 20) (atom 3))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.two_rules (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_44 :
    valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (atom 3) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.head _)
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head
    _)) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3)))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (conj (atom 19) (imp (atom 7) bot)) (conj (imp (atom 11) bot) (conj (imp (atom 3) bot) (atom
         6))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_48 :
    valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (conj (atom 7) (imp (atom 19) bot)) (conj (imp (atom 12) bot) (disj (atom 20) (atom 3))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _))))))))))))

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (atom 1)]
      (atom 3) :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.nested (.head _) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.tail _ (.head _)) (.use (.head _))))) (.use (.head _)))))))))))))

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (atom 1)]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (conj (atom 19) (imp (atom 7) bot)) (conj (imp (atom 11) bot) (conj (imp (atom 3) bot) (atom
         6))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_54 :
    valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (conj (atom 7) (imp (atom 19) bot)) (conj (imp (atom 12) bot) (disj (atom 20) (atom 3))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _))))))))))))

theorem stage_55 :
    ¬valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_56 :
    valid
      [(conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.head _) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.use (.head _))))) (.use (.head
    _))))))))))

theorem stage_57 :
    ¬valid
      [(conj (imp (atom 7) bot) (imp (atom 11) bot))]
      (atom 3) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_58 :
    ¬valid
      [(conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (conj (conj (atom 19) (imp (atom 7) bot)) (conj (imp (atom 11) bot) (conj (imp (atom 3) bot) (atom
         6))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_60 :
    valid
      [(conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (conj (conj (atom 7) (imp (atom 19) bot)) (conj (imp (atom 12) bot) (disj (atom 20) (atom 3))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))

theorem stage_61 :
    ¬valid
      [(conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_62 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (atom 1)]
      (atom 3) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.nested (.head _)
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _)) (.use
    (.head _))))) (.use (.head _)))))))))))))

theorem stage_63 :
    ¬valid
      [(conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (atom 1)]
      (atom 3) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_64 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (conj (atom 19) (imp (atom 7) bot)) (conj (imp (atom 11) bot) (conj (imp (atom 3) bot) (atom
         6))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_65 :
    valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (conj (atom 7) (imp (atom 19) bot)) (conj (imp (atom 12) bot) (disj (atom 20) (atom 3))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _)))))))))))))))

theorem stage_66 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_67 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_68 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_69 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 7) bot),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_70 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 7) bot),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_71 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_72 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 12) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_73 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_74 :
    ¬valid
      [(imp (conj (atom 19) (atom 12)) bot),
       (imp (conj (atom 7) (atom 11)) bot),
       (conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 6) (imp (atom 7) bot)) (imp (imp (atom 7) bot) (atom 6))),
       (imp (atom 1) (imp (atom 19) bot)),
       (imp (atom 7) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 5 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1)]
      (atom 3) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.head _) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.tail _ (.head _)) (.use (.head _))))) (.use (.head _))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 7) bot) (imp (atom 11) bot)),
       (conj (conj (atom 7) (imp (atom 19) bot)) (conj (imp (atom 12) bot) (disj (atom 20) (atom 3))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (imp (atom 7) bot),
       (imp (atom 1) (imp (atom 19) bot)),
       (atom 1),
       (imp (atom 12) bot)]
      (atom 3) :=
  (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.head _) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.use (.head _))))) (.use (.head _)))))))))

theorem menu_4 :
    valid
      [(imp (atom 7) bot),
       (conj (conj (atom 7) (imp (atom 19) bot)) (conj (imp (atom 12) bot) (disj (atom 20) (atom 3))))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))

theorem menu_5 :
    valid
      [(conj (imp (atom 20) (disj (atom 19) (atom 12))) (imp (disj (atom 19) (atom 12)) (atom 20))),
       (conj (imp (atom 3) (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12) (atom
         11)) bot)))) (imp (conj (imp (atom 19) bot) (conj (imp (atom 7) bot) (imp (conj (atom 12)
         (atom 11)) bot))) (atom 3))),
       (conj (conj (atom 7) (imp (atom 19) bot)) (conj (imp (atom 12) bot) (disj (atom 20) (atom 3))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _))))))))))))

end Tests.Persistence.SurplusValue
