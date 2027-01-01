module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ExternalWorld (061)

A display appears to show two correctly placed hands. External props remain logically possible.
Compare ordinary support with support when the presupposition of externality is withdrawn. Neither
test establishes knowledge.

 0  a  hands appear at both locations
 1  b  props possible
 2  c  credible prop warning received
 3  d  warning rebutted if present
 4  e  externality assumed
 5  f  independent location check passes
 6  g  ordinary display warrant
 7  h  display warrant with externality withheld
 8  i  perception licensed independently of externality
 9  j  rebuttal independently available without externality
-/

namespace Tests.Persistence.ExternalWorld

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 69 -/

theorem stage_1 :
    ¬valid
      [(atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (imp (atom 1)
         bot))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (imp (atom 1)
         bot)) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  counter [7, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head
    _))))))))))))

theorem stage_3 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  counter [7, 7, 7, 0, 7, 7, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (imp (atom 3) bot)]
      (atom 6) :=
  counter [7, 7, 7, 0, 7, 7, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 3)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head _))))))))))))

theorem stage_6 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 3)]
      (conj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_7 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 3)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.use (.head _))))))))))))

theorem stage_8 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 3)]
      (conj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_9 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.use (.head _))))))))))))

theorem stage_10 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3)]
      (conj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_11 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.head _)) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.use (.head _))))))))))))

theorem stage_12 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8)]
      (conj (atom 6) (atom 7)) :=
  (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail
    _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.use (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.use (.head _))))))))))))

theorem stage_13 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8)]
      (atom 6) :=
  counter [7, 7, 7, 7, 7, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8)]
      (conj (atom 6) (atom 7)) :=
  counter [7, 7, 7, 7, 7, 0, 0, 0, 7] rfl

theorem stage_15 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _
    (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.two_rules (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use
    (.head _))))))))))))))))))

theorem stage_16 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot)]
      (atom 6) :=
  counter [7, 7, 7, 7, 7, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot)]
      (atom 6) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot),
       (imp (atom 5) bot)]
      (atom 6) :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot),
       (imp (atom 5) bot)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.tail _ (.head _)) (.absurd (.head _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.absurd (.head _)))))))))

theorem stage_22 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot),
       (atom 5)]
      (atom 6) :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot),
       (atom 5)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_24 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _))))))))))))

theorem stage_25 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head
    _)) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head
    _))))))))))))))))))

theorem stage_26 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _))))))))))))

theorem stage_27 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.use (.head _))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head
    _)) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _))))))))))))))))))

theorem stage_28 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (conj
         (atom 3) (atom 9))))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp
         (atom 2) bot) (conj (atom 3) (atom 9)))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _))))))))))))

theorem stage_29 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (conj
         (atom 3) (atom 9))))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp
         (atom 2) bot) (conj (atom 3) (atom 9)))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 7, 0] rfl

theorem stage_30 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (conj
         (atom 3) (atom 9))))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp
         (atom 2) bot) (conj (atom 3) (atom 9)))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4),
       (atom 9)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _))))))))))))

theorem stage_31 :
    valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (conj
         (atom 3) (atom 9))))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp
         (atom 2) bot) (conj (atom 3) (atom 9)))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4),
       (atom 9)]
      (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.use (.head
    _)))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
    (.use (.head _)))))))))))))))))))

theorem stage_32 :
    valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))))))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6)))]
      (atom 6) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  counter [7, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (imp (atom 2) bot) (atom 5)) (conj (atom 4) (conj (atom
         6) (imp (atom 7) bot)))))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (conj (atom 2) (imp (atom 3) bot)) (atom 6))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _)))))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_38 :
    valid
      [(atom 0),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _))))))))))))

theorem stage_39 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6)))]
      (atom 6) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  counter [0, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (imp (atom 2) bot) (atom 5)) (conj (atom 4) (conj (atom
         6) (imp (atom 7) bot)))))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_42 :
    valid
      [(atom 0),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (conj (atom 2) (imp (atom 3) bot)) (atom 6))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail
    _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.use (.head _)))))))))

theorem stage_43 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_44 :
    valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 0),
       (atom 5),
       (atom 8),
       (atom 3)]
      (atom 6) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))

theorem stage_45 :
    ¬valid
      [(atom 0),
       (atom 5),
       (atom 8),
       (atom 3)]
      (atom 6) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 0),
       (atom 5),
       (atom 8),
       (atom 3)]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 7, 0, 7] rfl

theorem stage_47 :
    valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot)]
      (atom 6) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _) (.curry_rule (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))))))))))

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      (atom 6) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot)]
      (atom 6) :=
  counter [7, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (conj (conj (atom 0) (atom 1)) (conj (conj (imp (atom 2) bot) (atom 5)) (conj (atom 4) (conj (atom
         6) (imp (atom 7) bot)))))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_51 :
    valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (conj (conj (atom 2) (imp (atom 3) bot)) (atom 6))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail
    _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.use (.head _)))))))))

theorem stage_52 :
    ¬valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot)]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (imp (atom 1)
         bot))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (imp (atom 1)
         bot)) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(atom 0),
       (atom 1),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      bot :=
  counter [7, 7, 0, 0, 7, 7, 7, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7)))]
      bot :=
  counter [7, 7, 7, 0, 7, 7, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 7, 7, 0, 7, 7, 0, 0, 0] rfl

theorem stage_57 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (imp (atom 8) bot),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_58 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot))) (imp (conj
         (conj (conj (atom 0) (atom 5)) (atom 8)) (imp (atom 1) bot)) (atom 7))),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 0] rfl

theorem stage_60 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 7, 7] rfl

theorem stage_61 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8)]
      bot :=
  counter [7, 7, 7, 7, 7, 0, 0, 0, 7] rfl

theorem stage_62 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (atom 4),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot)]
      bot :=
  counter [7, 7, 7, 7, 7, 0, 0, 0, 0] rfl

theorem stage_63 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_64 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot),
       (imp (atom 5) bot)]
      bot :=
  counter [7, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_65 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (imp (atom 8) bot),
       (atom 5)]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 0, 0, 0] rfl

theorem stage_66 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5)]
      bot :=
  counter [7, 7, 7, 7, 0, 7, 7, 7, 7] rfl

theorem stage_67 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (atom
         3))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 7, 7] rfl

theorem stage_68 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (conj
         (atom 3) (atom 9))))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp
         (atom 2) bot) (conj (atom 3) (atom 9)))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 0, 7, 0] rfl

theorem stage_69 :
    ¬valid
      [(atom 0),
       (atom 1),
       (atom 2),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (imp (atom 7) (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp (atom 2) bot) (conj
         (atom 3) (atom 9))))) (imp (conj (conj (conj (atom 0) (atom 5)) (atom 8)) (disj (imp
         (atom 2) bot) (conj (atom 3) (atom 9)))) (atom 7))),
       (atom 3),
       (atom 8),
       (atom 5),
       (atom 4),
       (atom 9)]
      bot :=
  counter [7, 7, 7, 7, 7, 7, 7, 7, 7, 7] rfl

/- Assumption menu certificates · 7 -/

theorem menu_1 :
    valid
      [(atom 0),
       (atom 5),
       (atom 8),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 3)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.use (.head _))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (conj (conj (atom 2) (imp (atom 3) bot)) (atom 6))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head
    _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _)))))))))

theorem menu_3 :
    valid
      [(atom 3),
       (conj (conj (atom 2) (imp (atom 3) bot)) (atom 6))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem menu_4 :
    valid
      [(atom 0),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6))),
       (atom 3)]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.use (.head _))))))))))))

theorem menu_5 :
    valid
      [(atom 0),
       (imp (atom 2) bot),
       (atom 5),
       (atom 8),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6)))]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.use (.head _))))))))))))

theorem menu_6 :
    valid
      [(imp (atom 2) bot),
       (conj (conj (atom 2) (imp (atom 3) bot)) (atom 6))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))

theorem menu_7 :
    valid
      [(atom 0),
       (imp (atom 2) bot),
       (atom 4),
       (atom 5),
       (conj (imp (atom 6) (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom 8))) (disj (imp
         (atom 2) bot) (atom 3)))) (imp (conj (conj (conj (atom 0) (atom 5)) (disj (atom 4) (atom
         8))) (disj (imp (atom 2) bot) (atom 3))) (atom 6)))]
      (atom 6) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.use (.head _))))))))))))

end Tests.Persistence.ExternalWorld
