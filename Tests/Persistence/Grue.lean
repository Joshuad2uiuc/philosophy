module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Grue (036)

A stream is blue from the first stone. Whole-stream hypotheses are all green or all blue. Record
the empty sample, first and second observations, then a fixed tail from the third. Initial silence
costs nothing.

 4  e  all blue throughout the tail
 5  f  fit to observations required at every nonempty stage
 8  i  all blue after one
13  n  all blue after two
18  s  silent initially, otherwise predicts all green
-/

namespace Tests.Persistence.Grue

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  (.both (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.use (.head _))))))

theorem stage_2 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot),
       (atom 13)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot),
       (atom 13)]
      (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (imp (atom 8) (atom 13)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.use (.head _)))))))

theorem stage_7 :
    ¬valid
      [(atom 18),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(atom 18),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (imp (atom 8) (atom 13)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)))))))

theorem stage_9 :
    ¬valid
      [(atom 18),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(atom 18),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (imp (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (imp (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_14 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot),
       (disj (atom 18) (imp (atom 18) bot))]
      (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd (.head
    _))))))))))

theorem stage_15 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot))]
      (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_16 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use
    (.head _))))))) (.use (.head _))))))

theorem stage_17 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13))]
      (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_18 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (imp (imp (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.cases_on_or (.head _) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.absurd (.head _)))))) (.use (.head _)))) (.unpack (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd
    (.head _)))))))))) (.use (.head _)))))))

theorem stage_19 :
    ¬valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.use (.head
    _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack
    (.tail _ (.head _)) (.use (.head _))))))

theorem stage_22 :
    valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      (imp (conj (atom 8) (imp (atom 13) bot)) (atom 18)) :=
  (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd
    (.head _))))))))

theorem stage_23 :
    valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      (conj (atom 8) (conj (atom 13) (atom 4))) :=
  (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.use (.head
    _)))) (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.head _))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.tail _ (.head _))))))))

theorem stage_24 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 18) bot),
       (atom 4),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.use (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head _))))))

theorem stage_25 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4))))]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(imp (atom 18) bot),
       (atom 4),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (conj (imp (atom 18) bot) (conj (imp (atom 8) bot) (conj (atom 13) (atom 4))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))

theorem stage_29 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 18) bot),
       (atom 4),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 18) bot),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  (.both (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head
    _))))))

theorem stage_31 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4))))]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(imp (atom 18) bot),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (conj (imp (atom 18) bot) (conj (imp (atom 8) bot) (conj (atom 13) (atom 4))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))

theorem stage_35 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 18) bot),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    valid
      [(atom 13),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  (.both (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.use (.head
    _)))) (.use (.head _)))

theorem stage_37 :
    ¬valid
      [(atom 13)]
      (conj (atom 8) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    valid
      [(imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  (.both (.step (.head _) (.tail _ (.head _)) (.unpack (.head _) (.use (.head _)))) (.step (.head
    _) (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head _))))))

theorem stage_39 :
    ¬valid
      [(atom 13),
       (conj (imp (atom 18) bot) (conj (imp (atom 8) bot) (conj (atom 13) (atom 4))))]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(atom 13),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_41 :
    ¬valid
      [(atom 13),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 18) bot),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot),
       (atom 13)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(atom 18),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(atom 18),
       (conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 7 -/

theorem menu_1 :
    valid
      [(imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 5)]
      (conj (atom 8) (atom 13)) :=
  (.both (.step (.head _) (.tail _ (.head _)) (.unpack (.head _) (.use (.head _)))) (.step (.head
    _) (.tail _ (.head _)) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.use (.head _))))))

theorem menu_2 :
    valid
      [(imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (atom 13),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_3 :
    valid
      [(atom 5),
       (atom 13),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))

theorem menu_4 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))

theorem menu_5 :
    valid
      [(conj (disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom
         4)) (imp (atom 4) (atom 13)))) (imp (imp (atom 18) bot) (conj (imp (atom 8) (atom 13))
         (imp (atom 13) (atom 4))))),
       (atom 5),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))

theorem menu_6 :
    valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (atom 4),
       (imp (atom 5) (conj (atom 8) (conj (atom 13) (atom 4)))),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem menu_7 :
    valid
      [(disj (conj (imp (atom 8) (atom 13)) (imp (atom 13) (atom 8))) (conj (imp (atom 13) (atom 4)) (imp
         (atom 4) (atom 13)))),
       (atom 4),
       (atom 5),
       (conj (imp (atom 18) bot) (conj (atom 8) (imp (atom 13) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

end Tests.Persistence.Grue
