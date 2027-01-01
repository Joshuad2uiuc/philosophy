module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Maximin (090)

Compare A paying six twice with B paying either one or six below and fifteen above. The same two
positions get equal weight in the utility comparison.

 0  a  six suffices
 1  b  B is strictly selected
 3  d  one is intolerable
11  l  gains above six carry little weight
12  m  A strictly wins under the common utility schedule
15  p  units through six count double rather than once
17  r  A is strictly selected
19  t  B also guarantees six
20  u  the parties lack reliable odds
-/

namespace Tests.Persistence.Maximin

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 50 -/

theorem stage_1 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot)]
      (atom 17) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0)]
      (atom 17) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3)]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_6 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_7 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (conj (imp (imp (atom 19) bot) (atom 17)) (imp (atom 19) (conj (imp (atom 17) bot) (imp
      (atom 1) bot)))) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_8 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (atom 17) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_9 :
    valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (conj (imp (imp (atom 19) bot) (atom 17)) (imp (atom 19) (conj (imp (atom 17) bot) (imp
      (atom 1) bot)))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))))))) (.intro_imp
    (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _)))))))))))

theorem stage_10 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (conj (imp (imp (atom 19) bot) (atom 17)) (imp (atom 19) (conj (imp (atom 17) bot) (imp
      (atom 1) bot)))) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_13 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (conj (imp (imp (atom 19) bot) (atom 17)) (imp (atom 19) (conj (imp (atom 17) bot) (imp
      (atom 1) bot)))) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_14 :
    valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (conj (imp (imp (atom 19) bot) (atom 17)) (imp (atom 19) (atom 1))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.use (.head _)))))))) (.use (.head _)))))))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_16 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (conj (imp (imp (atom 19) bot) (atom 17)) (imp (atom 19) (atom 1))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))))) (.use (.head _)))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (conj (imp (imp (atom 19) bot) (atom 17)) (imp (atom 19) (atom 1))) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (atom 20),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12)))]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(atom 20),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (atom 19) (imp (atom 17) bot)) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (atom 19) (atom 12))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (atom 20),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 20),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (atom 11)]
      (atom 17) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))))))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(atom 20),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (atom 11)]
      (atom 17) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (conj (conj (atom 19) (imp (atom 17) bot)) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (conj (atom 19) (atom 12))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 20),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (atom 11)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (imp (atom 19) bot)]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))

theorem stage_32 :
    valid
      [(conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (imp (atom 19) bot)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (imp (atom 19) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 20),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (atom 11)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      (atom 17) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(atom 20),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (atom 11)]
      (atom 17) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (conj (conj (atom 19) (imp (atom 17) bot)) (imp (atom 1) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_38 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (conj (atom 19) (atom 12))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 20),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (atom 11)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3)]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 17) (imp (atom 19) bot)) (imp (imp (atom 19) bot) (atom 17))) (conj (imp
         (atom 1) (conj (atom 19) (imp (atom 12) bot))) (imp (conj (atom 19) (imp (atom 12) bot))
         (atom 1)))),
       (imp (atom 19) bot)]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_2 :
    valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (imp (atom
         12) bot)) (imp (imp (atom 12) bot) (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (atom 19) (atom 12))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _)))))))

theorem menu_4 :
    valid
      [(atom 20),
       (conj (imp (atom 12) (conj (imp (atom 19) bot) (atom 15))) (imp (conj (imp (atom 19) bot) (atom
         15)) (atom 12))),
       (conj (conj (imp (atom 17) (atom 12)) (imp (atom 12) (atom 17))) (conj (imp (atom 1) (conj (imp
         (atom 12) bot) (imp (atom 19) bot))) (imp (conj (imp (atom 12) bot) (imp (atom 19) bot))
         (atom 1)))),
       (imp (atom 19) bot),
       (atom 0),
       (atom 3),
       (imp (conj (atom 20) (conj (atom 0) (conj (atom 3) (atom 11)))) (atom 15)),
       (atom 11)]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))))))))

end Tests.Persistence.Maximin
