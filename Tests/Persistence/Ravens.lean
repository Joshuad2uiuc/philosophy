module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Ravens (065)

Four equiprobable scenes have one nonraven followed by one raven. The first two start with green
leaves and the last two with black stones. The second object determines universal truth. A row
specifies the four colors and a local verdict on the first leaf. The sample reveals the first
object only.

 0  a  scene one raven black
 1  b  scene two raven black
 2  c  scene three raven black
 3  d  scene four raven black
11  l  leaf accepted as local instance
15  p  contrapositive treated as equivalent
16  q  positive instances admitted
-/

namespace Tests.Persistence.Ravens

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 29 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11))]
      (conj (atom 11) (atom 0)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_2 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11))]
      (atom 11) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))

theorem stage_3 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11))]
      (disj (conj (conj (atom 0) (atom 1)) (imp (conj (atom 2) (atom 3)) bot)) (conj (disj (atom
      0) (atom 1)) (imp (disj (atom 2) (atom 3)) bot))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot))]
      (conj (atom 11) (atom 0)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot))]
      (disj (conj (conj (atom 0) (atom 1)) (imp (conj (atom 2) (atom 3)) bot)) (conj (disj (atom
      0) (atom 1)) (imp (disj (atom 2) (atom 3)) bot))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (conj (atom 2) (atom 3)) bot)]
      (conj (atom 11) (atom 0)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_7 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (conj (atom 2) (atom 3)) bot)]
      (disj (conj (conj (atom 0) (atom 1)) (imp (conj (atom 2) (atom 3)) bot)) (conj (disj (atom
      0) (atom 1)) (imp (disj (atom 2) (atom 3)) bot))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_8 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (conj (atom 2) (atom 3)) bot)]
      (conj (imp (conj (atom 2) (atom 3)) bot) (atom 11)) :=
  (.both (.use (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (disj (atom 2) (atom 3)) bot)]
      (conj (atom 11) (atom 0)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_10 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (disj (atom 2) (atom 3)) bot)]
      (conj (imp (conj (atom 2) (atom 3)) bot) (atom 11)) :=
  (.both (.intro_imp (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))
    (.use (.head _)))))) (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _)))))))

theorem stage_11 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (disj (atom 2) (atom 3)) bot)]
      (disj (conj (conj (atom 0) (atom 1)) (imp (conj (atom 2) (atom 3)) bot)) (conj (disj (atom
      0) (atom 1)) (imp (disj (atom 2) (atom 3)) bot))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.take_right (.both (.take_left
    (.use (.head _))) (.intro_imp (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))) (.take_right (.both (.take_right (.use (.head _))) (.intro_imp
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))))))))

theorem stage_12 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      (conj (atom 11) (atom 0)) :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      (disj (conj (conj (atom 0) (atom 1)) (imp (conj (atom 2) (atom 3)) bot)) (conj (disj (atom
      0) (atom 1)) (imp (disj (atom 2) (atom 3)) bot))) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_14 :
    valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      (conj (atom 11) (disj (conj (conj (atom 2) (atom 3)) (imp (conj (atom 0) (atom 1)) bot))
      (conj (disj (atom 2) (atom 3)) (imp (disj (atom 0) (atom 1)) bot)))) :=
  (.both (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left
    (.both (.both (.use (.tail _ (.head _))) (.use (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))

theorem stage_15 :
    ¬valid
      [(atom 16),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      (conj (atom 11) (atom 0)) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    ¬valid
      [(atom 16),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      (conj (atom 11) (disj (conj (conj (atom 2) (atom 3)) (imp (conj (atom 0) (atom 1)) bot))
      (conj (disj (atom 2) (atom 3)) (imp (disj (atom 0) (atom 1)) bot)))) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    valid
      [(atom 16),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      (disj (conj (conj (atom 2) (atom 3)) (imp (conj (atom 0) (atom 1)) bot)) (conj (disj (atom
      2) (atom 3)) (imp (disj (atom 0) (atom 1)) bot))) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.both (.both
    (.use (.tail _ (.head _))) (.use (.tail _ (.tail _ (.head _))))) (.intro_imp (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _)))))))))))

theorem stage_18 :
    ¬valid
      [(imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (atom 15) (atom 16))]
      (conj (atom 11) (atom 0)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_19 :
    ¬valid
      [(imp (conj (atom 15) (atom 16)) (atom 11))]
      (conj (atom 11) (atom 0)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (atom 15) (atom 16))]
      (conj (atom 11) (atom 0)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_21 :
    ¬valid
      [(imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (conj (atom 11) (imp (atom 0) bot)) (conj (conj (atom 1) (atom 2)) (atom 3)))]
      bot :=
  counter [0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (conj (atom 15) (atom 16)) (imp (atom 11) bot))]
      bot :=
  (.curry_rule (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _))))))))

theorem stage_23 :
    ¬valid
      [(imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (atom 15) (atom 16))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_26 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (conj (atom 2) (atom 3)) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (imp (disj (atom 2) (atom 3)) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 15) (atom 16)),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7] rfl

theorem stage_29 :
    ¬valid
      [(atom 16),
       (imp (conj (atom 15) (atom 16)) (atom 11)),
       (conj (disj (atom 0) (atom 1)) (imp (conj (atom 0) (atom 1)) bot)),
       (conj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 0 -/
-- The menu search supplied no additional Lean certificates for this topic.

end Tests.Persistence.Ravens
