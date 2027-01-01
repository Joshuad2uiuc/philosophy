module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · MasterArgument (054)

The same tree occurs in two represented scenes A and B. All visible details except a print match.
The actual act of imagining A is external to both scenes. A positive match allows extra details.

 0  a  I imagine A
 1  b  A has an observer
 2  c  B has an observer
 3  d  A has a print
 4  e  B has a print
 5  f  all actual viewing in B uses the walkway
 6  g  my viewpoint is represented in A
-/

namespace Tests.Persistence.MasterArgument

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 53 -/

theorem stage_1 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _)))))

theorem stage_2 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3)))) :=
  counter [7, 0, 7, 0, 7] rfl

theorem stage_3 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _)))))

theorem stage_4 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4))]
      (conj (atom 2) (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3)))) :=
  counter [7, 0, 7, 0, 7, 0] rfl

theorem stage_5 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5)]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _)))))

theorem stage_6 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5)]
      (conj (atom 2) (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3)))) :=
  counter [7, 0, 7, 0, 7, 7] rfl

theorem stage_7 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _)))))

theorem stage_8 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      (conj (atom 2) (conj (imp (atom 3) (atom 4)) (imp (atom 4) (atom 3)))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head _)) (.absurd
    (.head _)))))))

theorem stage_9 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      (conj (atom 1) (atom 2)) :=
  counter [7, 0, 7, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))))

theorem stage_11 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      (conj (atom 1) (atom 2)) :=
  counter [7, 0, 7, 0, 0, 7] rfl

theorem stage_12 :
    valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))))

theorem stage_13 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1))]
      (conj (atom 1) (atom 2)) :=
  counter [7, 0, 7, 0, 0, 7, 0] rfl

theorem stage_14 :
    valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))))

theorem stage_15 :
    valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      (conj (atom 1) (atom 2)) :=
  (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _)))) (.use (.tail _ (.head _))))

theorem stage_16 :
    ¬valid
      [(atom 0),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [7, 7, 0, 0, 0, 7, 7] rfl

theorem stage_17 :
    ¬valid
      [(atom 0),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      (conj (atom 1) (atom 2)) :=
  counter [7, 7, 0, 0, 0, 7, 7] rfl

theorem stage_18 :
    valid
      [(atom 0),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      (atom 1) :=
  (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))

theorem stage_19 :
    ¬valid
      [(atom 0),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2)))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [7, 7, 0, 0, 0, 7, 7] rfl

theorem stage_20 :
    ¬valid
      [(atom 0),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2)))]
      (atom 1) :=
  counter [7, 0, 7, 0, 0, 7, 0] rfl

theorem stage_21 :
    valid
      [(atom 2),
       (imp (atom 6) (atom 1)),
       (atom 0),
       (imp (atom 1) bot),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _)))))

theorem stage_22 :
    ¬valid
      [(atom 2),
       (imp (atom 6) (atom 1))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [7, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(atom 2),
       (imp (atom 6) (atom 1)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (atom 2) (conj (imp (atom 3) bot) (imp (atom 4)
         bot))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(atom 2),
       (imp (atom 6) (atom 1)),
       (conj (atom 6) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_26 :
    ¬valid
      [(atom 2),
       (imp (atom 6) (atom 1)),
       (atom 0),
       (imp (atom 1) bot),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0] rfl

theorem stage_27 :
    valid
      [(atom 0),
       (atom 2),
       (imp (atom 6) (atom 1)),
       (imp (atom 1) bot),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.absurd (.head _)))))

theorem stage_28 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 6) (atom 1))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [7, 0, 7, 7, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 1) bot),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 6) (atom 1)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (atom 2) (conj (imp (atom 3) bot) (imp (atom 4)
         bot))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(atom 0),
       (atom 2),
       (imp (atom 6) (atom 1)),
       (conj (atom 6) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_32 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 6) (atom 1)),
       (imp (atom 1) bot),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0] rfl

theorem stage_33 :
    valid
      [(imp (atom 6) (atom 1)),
       (atom 2),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.head _))) (.use (.head _)))))

theorem stage_34 :
    ¬valid
      [(imp (atom 6) (atom 1))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    valid
      [(atom 2),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.use (.head _)))))

theorem stage_36 :
    ¬valid
      [(imp (atom 6) (atom 1)),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (atom 2) (conj (imp (atom 3) bot) (imp (atom 4)
         bot))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_37 :
    valid
      [(imp (atom 6) (atom 1)),
       (conj (atom 6) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_38 :
    ¬valid
      [(imp (atom 6) (atom 1)),
       (atom 2),
       (imp (atom 2) (atom 4))]
      bot :=
  counter [0, 0, 7, 0, 7, 0, 0] rfl

theorem stage_39 :
    valid
      [(imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2))),
       (atom 0),
       (imp (atom 1) bot),
       (imp (atom 3) bot)]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd
    (.head _)))) (.use (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.head _) (.absurd (.head _)))))

theorem stage_40 :
    ¬valid
      [(imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2)))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (imp (atom 3) bot)]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  counter [7, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (atom 2) (conj (imp (atom 3) bot) (imp (atom 4)
         bot))))]
      bot :=
  counter [7, 0, 7, 0, 0, 7, 0] rfl

theorem stage_43 :
    valid
      [(imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2))),
       (conj (atom 6) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_44 :
    ¬valid
      [(imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2))),
       (atom 0),
       (imp (atom 1) bot),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (atom 2) (atom 4))]
      bot :=
  counter [7, 0, 7, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4))]
      bot :=
  counter [7, 0, 7, 0, 7, 0] rfl

theorem stage_47 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5)]
      bot :=
  counter [7, 0, 7, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(atom 0),
       (imp (atom 1) bot),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      bot :=
  counter [7, 0, 7, 0, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      bot :=
  counter [7, 0, 7, 0, 0, 7] rfl

theorem stage_50 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1))]
      bot :=
  counter [7, 0, 7, 0, 0, 7, 0] rfl

theorem stage_51 :
    ¬valid
      [(atom 0),
       (atom 2),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      bot :=
  counter [7, 7, 7, 0, 0, 7, 7] rfl

theorem stage_52 :
    ¬valid
      [(atom 0),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      bot :=
  counter [7, 7, 0, 0, 0, 7, 7] rfl

theorem stage_53 :
    ¬valid
      [(atom 0),
       (imp (atom 3) bot),
       (imp (conj (atom 2) (imp (atom 5) bot)) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2)))]
      bot :=
  counter [7, 0, 7, 0, 0, 7, 0] rfl

/- Assumption menu certificates · 10 -/

theorem menu_1 :
    valid
      [(atom 2),
       (imp (atom 2) (atom 4))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.use (.head _)))))

theorem menu_2 :
    valid
      [(atom 2),
       (imp (atom 6) (atom 1)),
       (conj (atom 6) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem menu_3 :
    valid
      [(atom 2),
       (imp (atom 2) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot))]
      bot :=
  (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.use (.head
    _)))))

theorem menu_4 :
    valid
      [(atom 2),
       (imp (atom 3) bot)]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.use (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd
    (.head _)))))

theorem menu_5 :
    valid
      [(imp (atom 3) bot),
       (imp (atom 6) (atom 1)),
       (conj (atom 6) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem menu_6 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (atom 6))]
      bot :=
  (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))))

theorem menu_7 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (imp (atom 2) (atom 4)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2)))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.use (.head _))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head
    _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _)))))))

theorem menu_8 :
    valid
      [(imp (atom 6) (atom 1)),
       (conj (atom 6) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem menu_9 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (imp (atom 2) (atom 4)),
       (atom 5),
       (imp (atom 5) (imp (atom 4) bot)),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2)))]
      bot :=
  (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.head _)) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _)))))))

theorem menu_10 :
    valid
      [(atom 0),
       (imp (atom 1) bot),
       (imp (atom 3) bot),
       (imp (atom 6) (atom 1)),
       (imp (atom 0) (disj (atom 6) (atom 2)))]
      (conj (atom 2) (imp (atom 3) (atom 4))) :=
  (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.cases_on_or (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _)))) (.use (.head _))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _)))))

end Tests.Persistence.MasterArgument
