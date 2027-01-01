module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · FunctionArgument (080)

Both outer phases are excellent. Compare a middle phase with the corresponding phase of an
available perfect life. The only ranking question is whether that rival wins. Nonexercise when
able is deliberate unless excused.

 1  b  blameworthy specifically for refusal
 3  d  perfect rival defeats this life
 4  e  excellent performance
 6  g  grave external loss
14  o  opportunity available
17  r  refusal has independent excuse
23  x  exercise occurs
-/

namespace Tests.Persistence.FunctionArgument

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 59 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (imp (atom 23) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 14) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 14) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.use (.head _))))))))

theorem stage_4 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (atom 14)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (atom 14),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_6 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (atom 14),
       (imp (atom 17) bot)]
      (conj (atom 1) (atom 3)) :=
  (.both (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.use (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail
    _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.unpack (.head
    _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))))))))

theorem stage_7 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_8 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (conj (atom 1) (atom 3)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))))))))))

theorem stage_10 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot),
       (imp (atom 6) (atom 14))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.cases_on_or (.tail _
    (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.use (.head _)))))))))))))))

theorem stage_13 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot),
       (imp (atom 6) (atom 14))]
      (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.use (.head _))))))))))))))

theorem stage_14 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 17) bot),
       (imp (atom 6) (atom 14))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_15 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 17) bot),
       (imp (atom 6) (atom 14))]
      (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 17) bot)]
      (conj (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))) :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 17) bot)]
      (imp (atom 1) (atom 3)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.head _))) (.unpack
    (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))))) (.use (.head _))))))))))))

theorem stage_19 :
    valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1)))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (conj (imp (atom 14) bot) (atom 6)) (conj (imp (atom 1) bot) (atom 3)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (conj (atom 14) (imp (atom 23) bot)) (conj (imp (atom 17) bot) (imp (atom 1) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _))))))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.use (.head _))))))))))))))

theorem stage_26 :
    ¬valid
      [(imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1)))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (conj (imp (atom 14) bot) (atom 6)) (conj (imp (atom 1) bot) (atom 3)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (conj (atom 14) (imp (atom 23) bot)) (conj (imp (atom 17) bot) (imp (atom 1) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.use (.head _))))))))))))

theorem stage_30 :
    ¬valid
      [(imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(imp (atom 14) bot),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3)))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))

theorem stage_32 :
    ¬valid
      [(imp (atom 14) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3)))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 14) bot),
       (conj (conj (imp (atom 14) bot) (atom 6)) (conj (imp (atom 1) bot) (atom 3)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    valid
      [(imp (atom 14) bot),
       (conj (conj (atom 14) (imp (atom 23) bot)) (conj (imp (atom 17) bot) (imp (atom 1) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))

theorem stage_36 :
    ¬valid
      [(imp (atom 14) bot),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3)))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 23) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (conj (conj (imp (atom 14) bot) (atom 6)) (conj (imp (atom 1) bot) (atom 3)))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (conj (conj (atom 14) (imp (atom 23) bot)) (conj (imp (atom 17) bot) (imp (atom 1) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem stage_41 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (imp (atom 23) bot),
       (atom 14),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))))

theorem stage_43 :
    ¬valid
      [(imp (atom 23) bot),
       (atom 14),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (imp (atom 23) bot),
       (atom 14),
       (imp (atom 17) bot),
       (imp (atom 1) bot)]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.use (.head _)))))))))

theorem stage_45 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3)))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (conj (conj (imp (atom 14) bot) (atom 6)) (conj (imp (atom 1) bot) (atom 3)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _)))))))))

theorem stage_48 :
    valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (conj (conj (atom 14) (imp (atom 23) bot)) (conj (imp (atom 17) bot) (imp (atom 1) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))))))))))))

theorem stage_49 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot),
       (imp (atom 1) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (imp (atom 23) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 14) bot)]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 14) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (atom 14)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (atom 14),
       (imp (atom 17) bot)]
      bot :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_57 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot),
       (imp (atom 6) (atom 14))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_58 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 17) bot),
       (imp (atom 6) (atom 14))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(imp (atom 23) (atom 14)),
       (imp (atom 4) (atom 23)),
       (conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 17) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 7 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 14) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))

theorem menu_2 :
    valid
      [(imp (atom 14) bot),
       (conj (conj (atom 14) (imp (atom 23) bot)) (conj (imp (atom 17) bot) (imp (atom 1) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _)))))

theorem menu_3 :
    valid
      [(conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 14) bot),
       (imp (atom 6) (atom 14))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (imp (atom 23) bot),
       (atom 14),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _)))))))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (conj (atom 14) (imp (atom 4) bot))) (imp (conj (atom 14) (imp (atom 4) bot))
         (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot)]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))))))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (conj (atom 14) (imp (atom 23) bot)) (conj (imp (atom 17) bot) (imp (atom 1) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _))))))))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 1) (conj (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot))) (imp (conj
         (conj (atom 14) (imp (atom 23) bot)) (imp (atom 17) bot)) (atom 1))),
       (conj (imp (atom 3) (disj (conj (atom 14) (imp (atom 4) bot)) (atom 6))) (imp (disj (conj (atom
         14) (imp (atom 4) bot)) (atom 6)) (atom 3))),
       (imp (atom 23) bot),
       (imp (atom 17) bot),
       (imp (atom 6) (atom 14))]
      (imp (imp (atom 1) bot) (imp (atom 3) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.head _)) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.use (.head _)))))))))))))))

end Tests.Persistence.FunctionArgument
