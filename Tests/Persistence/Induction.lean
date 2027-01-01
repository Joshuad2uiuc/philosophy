module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Induction (004)

Two loaves nourished. A positive marker is now recorded. A comparison pair under comparable
conditions tests the same marker on one nourishing and one failing loaf. This is a diagnostic
comparison only.

 0  a  marker is a composition assay rather than color
 8  i  controls independent of training history
 9  j  agent justified
13  n  next loaf nourishes
15  p  marker positive on nourishing control
16  q  marker positive on failing control
19  t  following loaf nourishes
21  v  agent sees evidence
22  w  material license granted
-/

namespace Tests.Persistence.Induction

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 54 -/

theorem stage_1 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _))))))))

theorem stage_3 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _))))))))

theorem stage_4 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (atom 16)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _))))))))

theorem stage_5 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (atom 16)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_6 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (imp (atom 16) bot)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_7 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head
    _))))))))))))

theorem stage_8 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_9 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))))

theorem stage_10 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (imp (atom 21) bot),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (imp (atom 21) bot),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 22) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head
    _))))))))))

theorem stage_12 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (imp (atom 21) bot),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      (conj (atom 22) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      (conj (atom 22) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_14 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (imp (atom 13) bot)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))))

theorem stage_15 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (imp (atom 13) bot)]
      (conj (atom 22) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_16 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (imp (atom 13) bot)]
      (conj (atom 9) (atom 22)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)))))))))))))) (.unpack (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _)))))))))))

theorem stage_17 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (atom 13)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))))

theorem stage_18 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (atom 13)]
      (conj (atom 9) (atom 22)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _)))))))))))))) (.unpack (.tail _
    (.head _)) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _)))))))))))

theorem stage_19 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (atom 13)]
      (conj (atom 9) (atom 19)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (atom 15),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      (atom 9) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (conj (conj (atom 0) (conj (atom 15) (imp (atom 16) bot))) (conj (conj (atom 8) (conj (atom 21)
         (atom 22))) (conj (atom 9) (imp (atom 13) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (atom 15),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_26 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _))))))))

theorem stage_27 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_29 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_30 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (conj (conj (atom 0) (conj (atom 15) (imp (atom 16) bot))) (conj (conj (atom 8) (conj (atom 21)
         (atom 22))) (conj (atom 9) (imp (atom 13) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_31 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_32 :
    valid
      [(imp (atom 16) bot),
       (atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      (atom 9) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _))))))))

theorem stage_33 :
    ¬valid
      [(imp (atom 16) bot)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.use (.head _)))))

theorem stage_35 :
    ¬valid
      [(imp (atom 16) bot),
       (conj (conj (atom 0) (conj (atom 15) (imp (atom 16) bot))) (conj (conj (atom 8) (conj (atom 21)
         (atom 22))) (conj (atom 9) (imp (atom 13) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_36 :
    ¬valid
      [(imp (atom 16) bot),
       (atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 15),
       (atom 21),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9)))]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(atom 15),
       (atom 21),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    valid
      [(conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail
    _ (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.use (.head _)))))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (conj (conj (atom 0) (conj (atom 15) (imp (atom 16) bot))) (conj (conj (atom 8) (conj (atom 21)
         (atom 22))) (conj (atom 9) (imp (atom 13) bot))))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 15),
       (atom 21),
       (imp (atom 16) bot),
       (atom 8)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_43 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_45 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (atom 16)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_47 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (atom 16)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_48 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (imp (atom 16) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_49 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (imp (atom 16) bot),
       (atom 8)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_50 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 0) bot),
       (imp (atom 16) bot),
       (atom 8)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_51 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_52 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (imp (atom 21) bot),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_53 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (imp (atom 13) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_54 :
    ¬valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8),
       (atom 13)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 7] rfl

/- Assumption menu certificates · 16 -/

theorem menu_1 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(atom 15),
       (imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem menu_3 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem menu_4 :
    valid
      [(conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem menu_5 :
    valid
      [(atom 21),
       (imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.use (.head _)))))

theorem menu_6 :
    valid
      [(atom 15),
       (atom 0),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_7 :
    valid
      [(conj (imp (atom 22) (atom 15)) (imp (atom 15) (atom 22))),
       (atom 0),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_8 :
    valid
      [(conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 0),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_9 :
    valid
      [(atom 21),
       (atom 0),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_10 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))

theorem menu_11 :
    valid
      [(conj (imp (atom 22) (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8))) (imp (conj (conj (atom
         15) (imp (atom 16) bot)) (atom 8)) (atom 22))),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.use (.head _)))))))))

theorem menu_12 :
    valid
      [(imp (atom 16) bot),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.use (.head _)))))

theorem menu_13 :
    valid
      [(atom 0),
       (atom 8),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_14 :
    valid
      [(atom 15),
       (conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (imp (atom 9) (conj (atom 22) (atom 21))) (imp (conj (atom 22) (atom 21)) (atom 9))),
       (atom 21),
       (atom 0),
       (imp (atom 16) bot),
       (atom 8)]
      (atom 9) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))))

theorem menu_15 :
    valid
      [(conj (imp (atom 22) (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0))) (imp
         (conj (conj (conj (atom 15) (imp (atom 16) bot)) (atom 8)) (atom 0)) (atom 22))),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.use (.head _))))))))

theorem menu_16 :
    valid
      [(atom 0),
       (conj (conj (imp (atom 0) bot) (atom 16)) (atom 22))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))

end Tests.Persistence.Induction
