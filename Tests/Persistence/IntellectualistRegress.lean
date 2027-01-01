module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · IntellectualistRegress (076)

One opener facing push and pull signs paired with a lamp. Ordinary trials lack an emergency
signal. Two separate emergency trials give the lamp priority. No claim about internal
representation.

 0  a  push on aligned push
 1  b  pull on aligned pull
 2  c  push on push sign with pull lamp
 3  d  pull on pull sign with push lamp
 4  e  obey lamp on first emergency conflict
 5  f  obey lamp on second emergency conflict
 6  g  recite the instruction correctly
 7  h  follow a trainer’s hand whenever it differs from the sign
-/

namespace Tests.Persistence.IntellectualistRegress

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 40 -/

theorem stage_1 :
    ¬valid
      [(conj (atom 0) (atom 1))]
      (conj (atom 2) (atom 3)) :=
  counter [7, 7, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6)]
      (conj (atom 2) (atom 3)) :=
  counter [7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2))]
      (conj (atom 2) (atom 3)) :=
  counter [7, 7, 7, 0, 0, 0, 7] rfl

theorem stage_4 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (conj (conj (atom 2) (atom 3)) (conj (imp (atom 4) bot) (imp (atom 5) bot))) :=
  counter [7, 7, 7, 7, 7, 0, 7] rfl

theorem stage_6 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4)]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_7 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4)]
      (conj (conj (atom 2) (atom 3)) (conj (imp (atom 4) bot) (imp (atom 5) bot))) :=
  counter [7, 7, 7, 7, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4)]
      (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) :=
  counter [7, 7, 7, 7, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_10 :
    valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5))]
      (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) :=
  (.both (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.use (.head _))))) (.both (.use (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))))))

theorem stage_11 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.use (.head _)))))

theorem stage_12 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5))]
      (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) :=
  (.both (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.use (.head _))))) (.both (.use (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))

theorem stage_13 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5))]
      (conj (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 7, 7, 7, 0, 7] rfl

theorem stage_14 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5)),
       (imp (atom 7) (imp (atom 2) bot))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.use (.head _)))))

theorem stage_15 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5)),
       (imp (atom 7) (imp (atom 2) bot))]
      (conj (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) (imp (atom 7) bot)) :=
  (.both (.both (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.use (.head _))))) (.both (.use (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))
    (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.head _)) (.use (.head _))))))))

theorem stage_16 :
    valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 7) (imp (atom 2) bot)),
       (conj (atom 0) (atom 1)),
       (imp (atom 1) (atom 3))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_17 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 7) (imp (atom 2) bot))]
      (conj (atom 2) (atom 3)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 1) (atom 3))]
      (conj (atom 2) (atom 3)) :=
  counter [7, 7, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (conj (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) (imp (atom 6) bot))]
      bot :=
  counter [0, 0, 7, 7, 7, 7, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (conj (conj (atom 2) (atom 3)) (atom 7))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_21 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 7) (imp (atom 2) bot)),
       (conj (atom 0) (atom 1)),
       (imp (atom 1) (atom 3))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0] rfl

theorem stage_22 :
    valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (imp (atom 7) (imp (atom 2) bot)),
       (conj (atom 0) (atom 1))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_23 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (imp (atom 7) (imp (atom 2) bot))]
      (conj (atom 2) (atom 3)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (conj (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) (imp (atom 6) bot))]
      bot :=
  counter [0, 0, 7, 7, 7, 7, 0] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (conj (conj (atom 2) (atom 3)) (atom 7))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (imp (atom 7) (imp (atom 2) bot)),
       (conj (atom 0) (atom 1))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(imp (atom 7) (imp (atom 2) bot)),
       (conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_28 :
    ¬valid
      [(imp (atom 7) (imp (atom 2) bot))]
      (conj (atom 2) (atom 3)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.use (.head _)))))

theorem stage_30 :
    ¬valid
      [(conj (conj (conj (atom 2) (atom 3)) (conj (atom 4) (atom 5))) (imp (atom 6) bot))]
      bot :=
  counter [0, 0, 7, 7, 7, 7, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (conj (atom 2) (atom 3)) (atom 7))]
      bot :=
  counter [0, 0, 7, 7, 0, 0, 0, 7] rfl

theorem stage_32 :
    ¬valid
      [(imp (atom 7) (imp (atom 2) bot)),
       (conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 0) (atom 1))]
      bot :=
  counter [7, 7] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 7, 7, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (atom 6),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5))]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5))]
      bot :=
  counter [7, 7, 7, 7, 7, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3)),
       (atom 4),
       (imp (conj (atom 4) (atom 1)) (atom 5)),
       (imp (atom 7) (imp (atom 2) bot))]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 0) (atom 2)),
       (imp (atom 1) (atom 3))]
      (conj (atom 2) (atom 3)) :=
  (.both (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.use (.head _)))))

theorem menu_2 :
    valid
      [(conj (atom 0) (atom 1)),
       (imp (atom 7) (imp (atom 2) bot)),
       (conj (conj (atom 2) (atom 3)) (atom 7))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))

theorem menu_3 :
    valid
      [(imp (atom 0) (atom 2)),
       (imp (atom 7) (imp (atom 2) bot)),
       (conj (conj (atom 2) (atom 3)) (atom 7))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))

theorem menu_4 :
    valid
      [(imp (atom 1) (atom 3)),
       (imp (atom 7) (imp (atom 2) bot)),
       (conj (conj (atom 2) (atom 3)) (atom 7))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))

end Tests.Persistence.IntellectualistRegress
