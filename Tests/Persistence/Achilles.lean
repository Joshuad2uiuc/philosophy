module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Achilles (011)

Use the earlier through-limit theorem for a scheduled race. At a meeting continue along two linear
unit intervals. Each runner moves forward at speed 1 or 1/2 in each. Lead comparisons concern this
continuation only.

 0  a  Achilles fast in interval one
 1  b  Achilles fast in interval two
 2  c  both speed bounds extend through limit
12  m  meeting at limit
19  t  tortoise fast in interval one
20  u  tortoise fast in interval two
-/

namespace Tests.Persistence.Achilles

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 44 -/

theorem stage_1 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_2 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2)]
      (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_4 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0)]
      (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0),
       (imp (atom 19) bot)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_6 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0),
       (imp (atom 19) bot)]
      (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) :=
  (.both (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.both (.use (.tail _ (.tail _
    (.head _)))) (.use (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem stage_7 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0),
       (imp (atom 19) bot)]
      (conj (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) (disj (atom 1) (imp (atom 20)
      bot))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0),
       (imp (atom 19) bot),
       (atom 20)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_9 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0),
       (imp (atom 19) bot),
       (atom 20)]
      (conj (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) (disj (atom 1) (imp (atom 20)
      bot))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (imp (atom 1) bot)),
       (imp (atom 19) bot),
       (atom 20)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_11 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (imp (atom 1) bot)),
       (imp (atom 19) bot),
       (atom 20)]
      (conj (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) (disj (atom 1) (imp (atom 20)
      bot))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (imp (atom 1) bot)),
       (imp (atom 19) bot),
       (atom 20)]
      (conj (atom 12) (disj (conj (atom 0) (imp (atom 19) bot)) (conj (conj (imp (atom 0) (atom
      19)) (imp (atom 19) (atom 0))) (conj (atom 1) (imp (atom 20) bot))))) :=
  (.both (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.unpack (.tail _ (.tail _ (.head
    _))) (.take_left (.both (.use (.head _)) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))

theorem stage_13 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (imp (atom 1) bot)),
       (atom 19),
       (atom 20)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_14 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (imp (atom 1) bot)),
       (atom 19),
       (atom 20)]
      (conj (atom 12) (disj (conj (atom 0) (imp (atom 19) bot)) (conj (conj (imp (atom 0) (atom
      19)) (imp (atom 19) (atom 0))) (conj (atom 1) (imp (atom 20) bot))))) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_15 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (atom 19),
       (atom 20)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_16 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (atom 19),
       (atom 20)]
      (conj (atom 12) (disj (conj (atom 0) (imp (atom 19) bot)) (conj (conj (imp (atom 0) (atom
      19)) (imp (atom 19) (atom 0))) (conj (atom 1) (imp (atom 20) bot))))) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_17 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (atom 19),
       (imp (atom 20) bot)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_18 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (atom 19),
       (imp (atom 20) bot)]
      (conj (atom 12) (disj (conj (atom 0) (imp (atom 19) bot)) (conj (conj (imp (atom 0) (atom
      19)) (imp (atom 19) (atom 0))) (conj (atom 1) (imp (atom 20) bot))))) :=
  (.both (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.unpack (.tail _ (.tail _ (.head
    _))) (.take_right (.both (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.intro_imp (.use (.tail _ (.head _))))) (.both (.use (.tail _
    (.head _))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))

theorem stage_19 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (atom 19),
       (imp (atom 20) bot)]
      (conj (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) (disj (atom 1) (imp (atom 20)
      bot))) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_20 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) bot),
       (imp (atom 20) bot)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

theorem stage_21 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) bot),
       (imp (atom 20) bot)]
      (conj (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) (disj (atom 1) (imp (atom 20)
      bot))) :=
  (.both (.both (.step (.head _) (.tail _ (.head _)) (.use (.head _))) (.both (.unpack (.tail _
    (.tail _ (.head _))) (.use (.head _))) (.use (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.take_right (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem stage_22 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) bot),
       (imp (atom 20) bot)]
      (atom 12) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) bot),
       (imp (atom 20) bot)]
      (conj (conj (atom 12) (conj (atom 0) (imp (atom 19) bot))) (disj (atom 1) (imp (atom 20)
      bot))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 2) (atom 12))]
      (atom 12) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(atom 2)]
      (atom 12) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (conj (conj (atom 2) (atom 12)) (conj (conj (atom 0) (imp (atom 19) bot)) (conj (imp (atom 1) bot)
         (atom 20))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (conj (conj (atom 2) (atom 12)) (conj (conj (imp (atom 0) (atom 19)) (imp (atom 19) (atom 0)))
         (conj (atom 1) (imp (atom 20) bot))))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    valid
      [(atom 2),
       (imp (atom 2) (atom 12))]
      (atom 12) :=
  (.step (.tail _ (.head _)) (.head _) (.use (.head _)))

theorem stage_30 :
    ¬valid
      [(atom 2),
       (conj (conj (atom 2) (atom 12)) (conj (conj (atom 0) (imp (atom 19) bot)) (conj (imp (atom 1) bot)
         (atom 20))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      [(atom 2),
       (conj (conj (atom 2) (atom 12)) (conj (conj (imp (atom 0) (atom 19)) (imp (atom 19) (atom 0)))
         (conj (atom 1) (imp (atom 20) bot))))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(atom 2),
       (imp (atom 2) (atom 12))]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      []
      (atom 12) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (conj (atom 2) (atom 12)) (conj (conj (atom 0) (imp (atom 19) bot)) (conj (imp (atom 1) bot)
         (atom 20))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (conj (atom 2) (atom 12)) (conj (conj (imp (atom 0) (atom 19)) (imp (atom 19) (atom 0)))
         (conj (atom 1) (imp (atom 20) bot))))]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (atom 0),
       (imp (atom 19) bot),
       (atom 20)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (imp (atom 1) bot)),
       (imp (atom 19) bot),
       (atom 20)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (imp (atom 1) bot)),
       (atom 19),
       (atom 20)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_41 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (atom 19),
       (atom 20)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (atom 19),
       (imp (atom 20) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (atom 2),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) bot),
       (imp (atom 20) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 2) (atom 12)),
       (conj (atom 0) (atom 1)),
       (imp (atom 19) bot),
       (imp (atom 20) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 1 -/

theorem menu_1 :
    valid
      [(imp (atom 2) (atom 12)),
       (atom 2)]
      (atom 12) :=
  (.step (.head _) (.tail _ (.head _)) (.use (.head _)))

end Tests.Persistence.Achilles
