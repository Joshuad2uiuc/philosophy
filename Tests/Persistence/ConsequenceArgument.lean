module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ConsequenceArgument (007)

One nontrivial act. Outcomes P and L are each available and match only the past and only the laws,
respectively. A joint match J, when available, agrees with actuality on both observed features. A
further unavailable history differs visibly. Only the stipulated reports are tested.

 0  a  P matches actual spoken word
 1  b  L matches word
 9  j  act also admits J
11  l  L matches hand movement
15  p  P matches actual hand movement
18  s  act admits another outcome differing on both and matching neither past nor laws
-/

namespace Tests.Persistence.ConsequenceArgument

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 33 -/

theorem stage_1 :
    valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot)]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_2 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot)]
      (conj (disj (atom 9) (disj (atom 15) (atom 11))) (disj (atom 9) (disj (atom 0) (atom 1)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_4 :
    valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (atom 1)]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_5 :
    valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (atom 1)]
      (conj (disj (atom 9) (disj (atom 15) (atom 11))) (disj (atom 9) (disj (atom 0) (atom 1)))) :=
  (.both (.unpack (.head _) (.take_right (.take_left (.use (.head _))))) (.take_right (.take_right
    (.use (.tail _ (.tail _ (.head _)))))))

theorem stage_6 :
    valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (atom 1)]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_7 :
    valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (atom 1)]
      (conj (disj (atom 9) (disj (atom 15) (atom 11))) (disj (atom 9) (disj (atom 0) (atom 1)))) :=
  (.both (.unpack (.head _) (.take_right (.take_left (.use (.head _))))) (.take_right (.take_right
    (.use (.tail _ (.tail _ (.head _)))))))

theorem stage_8 :
    valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (imp (atom 0) bot) (atom 1))]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_9 :
    valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (imp (atom 0) bot) (atom 1))]
      (conj (disj (atom 9) (disj (atom 15) (atom 11))) (disj (atom 9) (disj (atom 0) (atom 1)))) :=
  (.both (.unpack (.head _) (.take_right (.take_left (.use (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.take_right (.take_right (.use (.tail _ (.head _)))))))

theorem stage_10 :
    ¬valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (imp (atom 0) bot) (atom 1))]
      (disj (atom 9) (disj (conj (atom 15) (atom 0)) (conj (atom 11) (atom 1)))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1))]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_12 :
    valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1))]
      (disj (atom 9) (disj (conj (atom 15) (atom 0)) (conj (atom 11) (atom 1)))) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.take_right
    (.take_left (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_13 :
    ¬valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1))]
      (conj (conj (atom 15) (atom 0)) (conj (conj (atom 11) (atom 1)) (imp (atom 18) bot))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1))]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_15 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1))]
      (conj (conj (atom 15) (atom 0)) (conj (conj (atom 11) (atom 1)) (imp (atom 18) bot))) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_16 :
    valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 18) bot)]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_17 :
    valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 18) bot)]
      (conj (conj (atom 15) (atom 0)) (conj (conj (atom 11) (atom 1)) (imp (atom 18) bot))) :=
  (.both (.both (.unpack (.head _) (.use (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.use
    (.head _)))) (.both (.both (.unpack (.head _) (.use (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.head _))) (.use (.tail _ (.head _))))) (.use (.tail _ (.tail _ (.tail _ (.head
    _)))))))

theorem stage_18 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 18) bot)]
      (atom 9) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(conj (atom 15) (atom 11)),
       (conj (atom 0) (atom 1)),
       (imp (atom 18) bot)]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_20 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (conj (atom 0) (atom 1)),
       (imp (atom 18) bot)]
      (atom 9) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(conj (atom 15) (atom 11))]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem stage_22 :
    ¬valid
      []
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (conj (imp (atom 9) bot) (conj (atom 15) (imp (atom 11) bot))) (conj (imp (atom 0) bot)
         (atom 1)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (conj (imp (atom 9) bot) (imp (atom 18) bot)) (conj (conj (atom 15) (atom 11)) (conj (atom
         0) (atom 1))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(conj (atom 15) (atom 11))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (atom 1)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (imp (atom 0) bot) (atom 1))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (atom 15) (imp (atom 11) bot)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_32 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (imp (atom 9) bot),
       (conj (atom 0) (atom 1)),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (atom 15) (atom 11)),
       (conj (atom 0) (atom 1)),
       (imp (atom 18) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

/- Assumption menu certificates · 2 -/

theorem menu_1 :
    valid
      [(conj (atom 15) (atom 11))]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

theorem menu_2 :
    valid
      [(conj (atom 15) (imp (atom 11) bot))]
      (disj (atom 9) (disj (atom 15) (atom 11))) :=
  (.unpack (.head _) (.take_right (.take_left (.use (.head _)))))

end Tests.Persistence.ConsequenceArgument
