module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Miracles (049)

Five positives come from two or five independent roots. Prior odds are 1 to 9999. Original rates
are 9/10 and 1/10. Draw roots from the retained population without seeing discards. The protocol
likelihood ratio is separately observed. Threshold bits come from the arithmetic in the reply.

 5  f  protocol nine times likelier under occurrence
 6  g  protocol nine times likelier under nonoccurrence
 7  h  reports alone clear ratio 9999
11  l  reports alone clear ratio 1111
13  n  five distinct roots instead of two
17  r  retain every positive and half the negatives instead of all
19  t  reports alone clear ratio 89991
22  w  overall posterior exceeds one half
-/

namespace Tests.Persistence.Miracles

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 50 -/

theorem stage_1 :
    valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (atom 22) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.use (.head _)))))))))))))

theorem stage_2 :
    ¬valid
      [(imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    valid
      [(imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (conj (imp (atom 22) (atom 13)) (imp (atom 13) (atom 22))) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.head _) (.unpack (.head _)
    (.use (.head _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.use (.head _)))))))))))))))

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (conj (imp (atom 22) (atom 13)) (imp (atom 13) (atom 22))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (conj (imp (atom 22) (atom 13)) (imp (atom 13) (atom 22))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (conj (imp (atom 22) (atom 13)) (imp (atom 13) (atom 22))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (imp (conj (atom 13) (atom 5)) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))

theorem stage_11 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (imp (conj (atom 13) (atom 5)) (atom 22)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))

theorem stage_13 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (imp (atom 6) (imp (atom 22) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (imp (atom 6) (imp (atom 22) bot)) :=
  (.intro_imp (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _))))) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.use (.head _))))))))))))))

theorem stage_16 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (imp (conj (imp (atom 17) bot) (atom 13)) (atom 22)) :=
  counter [0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (conj (imp (atom 22) (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot)
      (atom 5))))) (imp (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot) (atom
      5)))) (atom 22))) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_18 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22))),
       (disj (atom 5) (imp (atom 5) bot))]
      (conj (imp (atom 22) (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot)
      (atom 5))))) (imp (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot) (atom
      5)))) (atom 22))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.head _)) (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.unpack (.head _) (.use (.head _))))))))))))) (.both (.intro_imp (.curry_rule (.tail _ (.tail
    _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.head _)) (.use (.head _)))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _)))))))))))))) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.cases_on_or (.head _) (.unpack (.head _) (.take_right (.use (.head _))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.absurd (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.head _)) (.unpack (.head _) (.take_left (.use (.tail _ (.head _))))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))) (.step (.tail _
    (.head _)) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.head _))) (.head _) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.absurd (.head _)))))))))))))))))))))))))

theorem stage_19 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22))),
       (disj (atom 22) (imp (atom 22) bot))]
      (conj (imp (atom 22) (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot)
      (atom 5))))) (imp (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot) (atom
      5)))) (atom 22))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.head _)) (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.unpack (.head _) (.use (.head _))))))))))))) (.both (.intro_imp (.curry_rule (.tail _ (.tail
    _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.use (.head _))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.use (.head _)))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))) (.unpack (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head
    _) (.unpack (.head _) (.take_right (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.unpack (.head _) (.take_left
    (.use (.tail _ (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))))))))))))))))))

theorem stage_20 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22))),
       (disj (atom 6) (imp (atom 6) bot)),
       (disj (atom 7) (imp (atom 7) bot)),
       (disj (atom 11) (imp (atom 11) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 19) (imp (atom 19) bot))]
      (conj (imp (atom 22) (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot)
      (atom 5))))) (imp (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot) (atom
      5)))) (atom 22))) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_21 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22))),
       (imp (imp (imp (atom 22) bot) bot) (atom 22))]
      (conj (imp (atom 22) (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot)
      (atom 5))))) (imp (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot) (atom
      5)))) (atom 22))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.head _)) (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.unpack (.head _) (.use (.head _))))))))))))) (.both (.intro_imp (.curry_rule (.tail _ (.tail
    _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.use (.head _))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.use (.head _)))) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _))))))))))))) (.unpack (.tail
    _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head
    _) (.unpack (.head _) (.take_right (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.unpack (.head _) (.take_left
    (.use (.tail _ (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.use (.head _)))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.use (.head _)))))))))))))))))))))))

theorem stage_22 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22))),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 6) bot) bot) (atom 6)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 11) bot) bot) (atom 11)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 19) bot) bot) (atom 19))]
      (conj (imp (atom 22) (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot)
      (atom 5))))) (imp (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot) (atom
      5)))) (atom 22))) :=
  counter [0, 0, 0, 0, 0, 2, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_23 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (imp (imp (conj (imp (atom 22) (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17)
      bot) (atom 5))))) (imp (conj (atom 13) (conj (imp (atom 6) bot) (disj (imp (atom 17) bot)
      (atom 5)))) (atom 22))) bot) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.head _))) (.curry_rule (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.intro_imp (.both (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head _)) (.use (.head _))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.tail _ (.head _))
    (.absurd (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.tail _ (.head _)) (.unpack (.head _) (.use
    (.head _)))))))) (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.tail _ (.head _)) (.cases_on_or (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.use (.head _))))) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.tail _ (.head _)) (.use (.head _)))) (.unpack (.head
    _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.cases_on_or (.head
    _) (.unpack (.head _) (.take_right (.use (.head _)))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.tail _ (.head _)) (.absurd (.head _)))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.tail _ (.head _)) (.unpack (.head _) (.take_left (.use (.tail _ (.head
    _))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.head _))))
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _)))))) (.use (.head _))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _)))))))))))) (.use (.head _)))))))))))))))))))

theorem stage_24 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot)]
      (atom 22) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot)]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (conj (conj (conj (conj (conj (conj (atom 13) (atom 17)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 7) bot)) (atom 11)) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (conj (conj (conj (conj (atom 13) (imp (atom 17) bot)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 22) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22))),
       (atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      (atom 22) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))))))))))))

theorem stage_31 :
    ¬valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22))),
       (conj (conj (conj (conj (conj (conj (atom 13) (atom 17)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 7) bot)) (atom 11)) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22))),
       (conj (conj (conj (conj (atom 13) (imp (atom 17) bot)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 22) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))) (.head _) (.use (.head _)))))))))))))))))))))

theorem stage_35 :
    ¬valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22))),
       (atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (atom 13),
       (imp (atom 17) bot)]
      (atom 22) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_37 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot)]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (atom 13),
       (imp (atom 17) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      (atom 22) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.use (.head _)))))))))))))

theorem stage_40 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (conj (conj (conj (conj (conj (conj (atom 13) (atom 17)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 7) bot)) (atom 11)) (imp (atom 22) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (conj (conj (conj (conj (atom 13) (imp (atom 17) bot)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 22) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use (.head
    _))))))))))))))))))

theorem stage_43 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 12 -/

theorem menu_1 :
    valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22)))]
      (atom 22) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem menu_2 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (atom 7)) (imp (atom 7) (atom 22))),
       (conj (conj (conj (conj (atom 13) (imp (atom 17) bot)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 22) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.use (.head _))))))))))))))))))

theorem menu_3 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_4 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22))),
       (conj (conj (conj (conj (atom 13) (imp (atom 17) bot)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 22) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))) (.head _) (.use (.head _)))))))))))))))))))))

theorem menu_5 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_6 :
    valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.use (.head _)))))))))))))))))

theorem menu_7 :
    valid
      [(atom 13),
       (imp (atom 17) bot),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (atom 22) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))))))))))))))))))

theorem menu_8 :
    valid
      [(conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22))),
       (conj (conj (conj (conj (atom 13) (imp (atom 17) bot)) (imp (atom 5) bot)) (imp (atom 6) bot))
         (imp (atom 22) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))))))))))))))))))

theorem menu_9 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (imp (atom 6) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_10 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (imp (atom 6) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_11 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7)))) (imp
         (disj (conj (atom 5) (atom 11)) (conj (imp (atom 5) bot) (atom 7))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_12 :
    ¬valid
      [(atom 13),
       (imp (atom 17) bot),
       (imp (atom 6) bot),
       (imp (conj (atom 5) (atom 6)) bot),
       (conj (conj (imp (atom 7) (conj (atom 13) (imp (atom 17) bot))) (imp (conj (atom 13) (imp (atom
         17) bot)) (atom 7))) (conj (conj (imp (atom 11) (atom 13)) (imp (atom 13) (atom 11)))
         (imp (atom 19) bot))),
       (conj (imp (atom 22) (disj (conj (atom 5) (atom 11)) (disj (conj (atom 6) (atom 19)) (conj (conj
         (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7))))) (imp (disj (conj (atom 5) (atom 11))
         (disj (conj (atom 6) (atom 19)) (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom
         7)))) (atom 22)))]
      (atom 22) :=
  counter [0, 0, 0, 0, 0, 6, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 6] rfl

end Tests.Persistence.Miracles
