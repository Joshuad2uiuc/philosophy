module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Implicature (077)

A cooperative weak report about two files, with at least one read. One row describes the actual
completion, speaker access and rival answers. No probabilities or complete grammar.

 0  a  both is eligible
 1  b  both read
 5  f  focus matches the earlier contrast
10  k  settles completion
12  m  exactly one mentioned earlier
15  p  exactly one is eligible
16  q  both is relevant
18  s  both is structurally available
-/

namespace Tests.Persistence.Implicature

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 45 -/

theorem stage_1 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0))]
      (imp (atom 1) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_2 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10)]
      (imp (atom 1) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head
    _)) (.use (.head _)))))))))))

theorem stage_3 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10),
       (atom 12)]
      (imp (atom 1) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head
    _)) (.use (.head _)))))))))))

theorem stage_4 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12)]
      (imp (atom 1) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (atom 12) (atom 15))]
      (imp (atom 1) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 7] rfl

theorem stage_6 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (atom 12) (atom 15))]
      (imp (atom 10) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head
    _)))))))))))))))

theorem stage_7 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15))]
      (imp (atom 1) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15))]
      (imp (atom 10) bot) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      (imp (atom 1) bot) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 7] rfl

theorem stage_10 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      (imp (atom 10) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.step (.head _) (.tail _ (.head _))
    (.use (.head _)))))))))))))))))

theorem stage_11 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      (imp (atom 1) bot) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      (imp (atom 10) bot) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      (imp (atom 10) (atom 1)) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_14 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (disj (atom 1) (imp (atom 1) bot))]
      (imp (atom 10) (atom 1)) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head
    _))))))))))))

theorem stage_15 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 10) (imp (atom 10) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 15) (imp (atom 15) bot)),
       (disj (atom 16) (imp (atom 16) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (imp (atom 10) (atom 1)) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_16 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (imp (atom 10) (atom 1)) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))
    (.use (.head _))))))))))

theorem stage_17 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 10) bot) bot) (atom 10)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 15) bot) bot) (atom 15)),
       (imp (imp (imp (atom 16) bot) bot) (atom 16)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (imp (atom 10) (atom 1)) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_18 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      (imp (imp (imp (atom 10) (atom 1)) bot) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.absurd (.head _)))))) (.use (.head
    _)))))))))

theorem stage_19 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10)]
      (imp (atom 1) bot) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10)]
      (imp (atom 10) (atom 1)) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_21 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10),
       (disj (atom 1) (imp (atom 1) bot))]
      (imp (atom 10) (atom 1)) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head
    _))))))))))))

theorem stage_22 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 10) (imp (atom 10) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 15) (imp (atom 15) bot)),
       (disj (atom 16) (imp (atom 16) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (imp (atom 10) (atom 1)) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_23 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (imp (atom 10) (atom 1)) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))) (.use (.head _))))))))))

theorem stage_24 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 10) bot) bot) (atom 10)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 15) bot) bot) (atom 15)),
       (imp (imp (imp (atom 16) bot) bot) (atom 16)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (imp (atom 10) (atom 1)) :=
  counter [0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_25 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10)]
      (imp (imp (imp (atom 10) (atom 1)) bot) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.absurd (.head _))))) (.use (.head _))))))))))

theorem stage_26 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot)]
      (imp (atom 1) bot) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10)]
      (imp (atom 1) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_28 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (conj (conj (imp (atom 10) bot) (atom 1)) (conj (atom 0) (atom 15)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (conj (atom 10) (conj (atom 0) (atom 15)))]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))))))

theorem stage_30 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10),
       (atom 1)]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _
    (.head _)) (.use (.head _))))))))))

theorem stage_31 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 18),
       (atom 16),
       (atom 10)]
      (imp (atom 1) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail
    _ (.head _)) (.use (.head _)))))))))))

theorem stage_32 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (imp (conj (atom 18) (atom 16)) (atom 0))]
      (imp (atom 1) bot) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(atom 18),
       (atom 16),
       (atom 10)]
      (imp (atom 1) bot) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (conj (conj (imp (atom 10) bot) (atom 1)) (conj (atom 0) (atom 15)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_35 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (conj (atom 10) (conj (atom 0) (atom 15)))]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))))))

theorem stage_36 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 18),
       (atom 16),
       (atom 10),
       (atom 1)]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail
    _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.head _) (.tail _ (.head _))
    (.use (.head _))))))))))

theorem stage_37 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10),
       (atom 12)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (atom 12) (atom 15))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5),
       (atom 10)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7, 0, 0, 7, 7, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10)]
      (imp (atom 1) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))

theorem menu_2 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (conj (atom 10) (conj (atom 0) (atom 15)))]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _))))))))))))

theorem menu_3 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10),
       (atom 12),
       (imp (atom 12) (atom 15))]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.use (.head _))))))))))))))

theorem menu_4 :
    valid
      [(imp (conj (conj (atom 10) (atom 1)) (atom 0)) bot),
       (imp (conj (conj (atom 10) (imp (atom 1) bot)) (atom 15)) bot),
       (atom 18),
       (atom 16),
       (imp (conj (atom 18) (atom 16)) (atom 0)),
       (atom 10),
       (atom 12),
       (imp (conj (atom 12) (atom 5)) (atom 15)),
       (atom 5)]
      bot :=
  (.curry_rule (.head _) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))) (.step (.head _) (.tail
    _ (.head _)) (.use (.head _))))))))))))))))

end Tests.Persistence.Implicature
