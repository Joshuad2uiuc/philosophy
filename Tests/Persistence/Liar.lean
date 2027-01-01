module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Liar (031)

Only the displayed proof tree of Liar.Alternatives.indirect is checked. One alias feeds the antecedent and
two successive unpackings feed its conditional. Packing stays available. When licensed, closed
detachment incurs no extra resource cost. No search over other proofs.

 3  d  detachment licensed
 6  g  Liar has both signs
 8  i  inner detachment succeeds in this tree
10  k  discharge may absorb two copies
11  l  alias points to the conditional name
18  s  detachment splits open resources
19  t  second temporary alias available
20  u  both unary unpackings legal
25  z  this tree closes
-/

namespace Tests.Persistence.Liar

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 33 -/

theorem stage_1 :
    valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (atom 25) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _))))))))))))))))))))

theorem stage_2 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (atom 25) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (imp (atom 8) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))

theorem stage_4 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (atom 25) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (imp (atom 8) bot) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (imp (atom 10) bot)]
      (atom 25) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (imp (atom 10) bot)]
      (conj (atom 8) (imp (atom 25) bot)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail
    _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.use (.head _)))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _ (.tail _
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use
    (.head _))) (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))) (.step (.head _) (.tail _ (.head
    _)) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head
    _))))))))))))))

theorem stage_8 :
    valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (atom 25) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))) (.use (.head _)))))))))))))))))))

theorem stage_9 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (conj (atom 8) (imp (atom 25) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(atom 6),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (atom 25) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    valid
      [(atom 11),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (atom 25) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.use (.head _))))))))))))))))))

theorem stage_12 :
    ¬valid
      [(atom 11),
       (atom 20),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (atom 25) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    valid
      [(atom 11),
       (atom 20),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (conj (imp (atom 25) (atom 3)) (imp (atom 3) (atom 25))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.use (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.use (.head _)))))))))))))))))))

theorem stage_14 :
    valid
      [(conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8)))]
      (atom 25) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.two_rules (.head _) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.use (.head _))))))))))))))))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (atom 25) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8)))]
      (atom 25) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 18) (conj (imp (atom 19) bot) (conj (atom 20) (conj (atom 3) (conj (atom 11) (imp
         (atom 8) bot))))))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 18) (conj (atom 19) (conj (imp (atom 10) bot) (atom 25))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.head _))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot))]
      (atom 25) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.two_rules (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head
    _))))))))))))))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (atom 25) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot))]
      (atom 25) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 18) (conj (imp (atom 19) bot) (conj (atom 20) (conj (atom 3) (conj (atom 11) (imp
         (atom 8) bot))))))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    valid
      [(conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 18) (conj (atom 19) (conj (imp (atom 10) bot) (atom 25))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)))
    (.cases_on_or (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.use (.head _))) (.step (.head _) (.tail _ (.head _)) (.use (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (imp (atom 10) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      [(atom 6),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(atom 11),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(atom 11),
       (atom 20),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 9 -/

theorem menu_1 :
    valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (atom 25) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _))))))))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (conj (atom 18) (conj (atom 19) (conj (imp (atom 10) bot) (atom 25))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.cases_on_or (.tail _ (.head _))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))

theorem menu_3 :
    valid
      [(conj (atom 11) (atom 6)),
       (atom 10),
       (conj (atom 18) (conj (atom 19) (conj (imp (atom 10) bot) (atom 25))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))))

theorem menu_4 :
    valid
      [(conj (atom 20) (atom 3)),
       (atom 10),
       (conj (atom 18) (conj (atom 19) (conj (imp (atom 10) bot) (atom 25))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (atom 10),
       (conj (atom 18) (conj (atom 19) (conj (imp (atom 10) bot) (atom 25))))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))))

theorem menu_6 :
    valid
      [(conj (atom 11) (atom 6)),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (atom 25) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))) (.use (.head _)))))))))))))))))))

theorem menu_7 :
    valid
      [(atom 10),
       (conj (atom 18) (conj (atom 19) (conj (imp (atom 10) bot) (atom 25))))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head
    _))))))

theorem menu_8 :
    valid
      [(atom 11),
       (conj (atom 20) (atom 3)),
       (conj (imp (atom 18) bot) (imp (atom 19) bot)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25)))]
      (atom 25) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _) (.two_rules
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _)))))))))))))))))))

theorem menu_9 :
    valid
      [(atom 11),
       (conj (atom 20) (atom 3)),
       (conj (atom 18) (atom 19)),
       (conj (imp (atom 8) (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18) bot)
         (atom 19))))) (imp (conj (conj (atom 11) (atom 20)) (conj (atom 3) (disj (imp (atom 18)
         bot) (atom 19)))) (atom 8))),
       (conj (imp (atom 25) (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10)))) (imp (conj (atom 8) (disj (disj (imp (atom 18) bot) (imp (atom 19) bot)) (atom
         10))) (atom 25))),
       (atom 10)]
      (atom 25) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.two_rules (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.use (.head _))))))))))))))))))

end Tests.Persistence.Liar
