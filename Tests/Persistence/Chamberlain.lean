module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Chamberlain (091)

Balances are fan 2, intermediary 1 or 3, Wilt 2 or 3. Reserve 1 and ceiling 3. Consent depends on
the immediate payer alone. Test a direct gift or the two relay orders, allowing an advance only
where specified.

 0  a  an advance before reimbursement is permitted
 1  b  advance then replenish is licensed
 2  c  Wilt starts at three
 3  d  Wilt consents to a direct payment
 5  f  receive then forward is licensed
 7  h  intermediary starts at three
 8  i  fan and intermediary consent to their leg
 9  j  intermediary and Wilt consent to their leg
17  r  the net shift to Wilt is reachable
-/

namespace Tests.Persistence.Chamberlain

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 88 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))

theorem stage_3 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      (atom 17) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot),
       (imp (atom 2) bot)]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.use (.head _))))))))))))))

theorem stage_5 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_7 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot),
       (disj (atom 1) (imp (atom 1) bot))]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.curry_rule (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))) (.nested (.tail _ (.head _))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.use (.head _)))))))))))))))))))

theorem stage_8 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot),
       (disj (atom 7) (imp (atom 7) bot))]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.curry_rule (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _))))))) (.step (.tail
    _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_9 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot),
       (disj (atom 17) (imp (atom 17) bot))]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.curry_rule (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.use (.head _)) (.nested (.tail _
    (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.use (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head
    _)))))))))))))))))))

theorem stage_10 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 9) (imp (atom 9) bot))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_11 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot),
       (imp (imp (imp (atom 17) bot) bot) (atom 17))]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.curry_rule (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _))))))) (.use (.head _))))))))))))))))

theorem stage_12 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 9) bot) bot) (atom 9))]
      (atom 17) :=
  counter [7, 2, 0, 0, 0, 4, 0, 2, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_13 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (imp (imp (atom 17) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.curry_rule (.head _) (.nested (.head
    _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.head _)
    (.use (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.use (.head _))))))))))))))))))))

theorem stage_14 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (atom 17) (imp (atom 2) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (atom 17) (imp (atom 2) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use
    (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.use (.head _))))))))))))))))

theorem stage_18 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (atom 17) (imp (atom 2) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use (.head _)))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.use (.head
    _))))))))))))))))

theorem stage_20 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (imp (atom 2) bot) (atom 17)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(atom 8),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(atom 8),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (imp (atom 2) bot) (atom 17)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (imp (atom 2) bot) (atom 17)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))))
      (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17))) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_26 :
    valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))))
      (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17))) :=
  (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _))))))))
    (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.use (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _
    (.tail _ (.head _)))) (.use (.head _))))))))) (.cases_on_or (.tail _ (.head _)) (.unpack
    (.head _) (.take_left (.use (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head
    _)))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head
    _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _))))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _)
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.use (.head _)))))))))))))))))))))))))

theorem stage_27 :
    valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 7) (imp (atom 7) bot))]
      (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))))
      (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17))) :=
  (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.use (.head _))))))))))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _)
    (.take_left (.use (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _)
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.absurd
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))))))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head _) (.take_left (.use
    (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd (.head _)))))))))))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.two_rules
    (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.curry_rule (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.use (.head _))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.use (.head _)))))))))))))))))))))))))

theorem stage_28 :
    valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 17) (imp (atom 17) bot))]
      (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))))
      (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17))) :=
  (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.use (.head _))))))))))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.take_left (.use (.head _)))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head
    _)))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.use (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.use (.head
    _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.use (.head _)))))))))))))))))))))))))

theorem stage_29 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 9) (imp (atom 9) bot))]
      (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))))
      (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17))) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_30 :
    valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (imp (imp (atom 17) bot) bot) (atom 17))]
      (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))))
      (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17))) :=
  (.both (.intro_imp (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.use (.head _))))))))))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.cases_on_or (.head _)
    (.unpack (.head _) (.take_left (.use (.head _)))) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head
    _)))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.take_right (.both (.use (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.use (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))))))) (.use (.head _))))))))))))))))))))))

theorem stage_31 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 9) bot) bot) (atom 9))]
      (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))))
      (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17))) :=
  counter [7, 2, 0, 0, 0, 4, 0, 2, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_32 :
    valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (imp (conj (imp (atom 17) (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom
      9))))) (imp (conj (imp (atom 2) bot) (disj (atom 3) (conj (atom 8) (atom 9)))) (atom 17)))
      bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.both (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.head _)) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail
    _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.use (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.curry_rule (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.head _)) (.unpack (.head
    _) (.take_left (.use (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.head _))
    (.two_rules (.head _) (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.take_left
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.absurd (.head _)))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head
    _) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.take_left (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))) (.use (.head _)))) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))))))) (.head
    _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.absurd (.head
    _))))))))))))))))))))))))))))))) (.nested (.head _) (.intro_imp (.unpack (.head _)
    (.cases_on_or (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use
    (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use (.head
    _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.use (.head _))))))))))))) (.use (.head _))))))))))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_34 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 1) (imp (atom 1) bot))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.nested (.tail _ (.head _)) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_35 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 7) (imp (atom 7) bot))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.step (.tail _
    (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.use (.head _)))))))))))))))))

theorem stage_36 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 17) (imp (atom 17) bot))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.head
    _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 9) (imp (atom 9) bot))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_38 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (imp (imp (atom 17) bot) bot) (atom 17))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 9) bot) bot) (atom 9))]
      (atom 17) :=
  counter [7, 2, 0, 0, 0, 4, 0, 2, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_40 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (imp (atom 17) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use (.head
    _))))))))))))))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (conj (conj (imp (atom 3) bot) (atom 8)) (conj (atom 9) (conj (imp (atom 2) bot) (atom 17))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_44 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_47 :
    valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 1) (imp (atom 1) bot))]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.nested (.tail _ (.head _)) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_48 :
    valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 7) (imp (atom 7) bot))]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))) (.step (.tail _
    (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head
    _) (.use (.head _)))))))))))))))))

theorem stage_49 :
    valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 17) (imp (atom 17) bot))]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.use (.head _)) (.nested (.tail _ (.head
    _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_50 :
    ¬valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 9) (imp (atom 9) bot))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_51 :
    valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (imp (imp (atom 17) bot) bot) (atom 17))]
      (atom 17) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))))

theorem stage_52 :
    ¬valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 9) bot) bot) (atom 9))]
      (atom 17) :=
  counter [7, 2, 0, 0, 0, 4, 0, 2, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_53 :
    valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (imp (imp (atom 17) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.two_rules
    (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.use (.head
    _))))))))))))))))))

theorem stage_54 :
    ¬valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (conj (conj (imp (atom 3) bot) (atom 8)) (conj (atom 9) (conj (imp (atom 2) bot) (atom 17))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_57 :
    valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))

theorem stage_58 :
    ¬valid
      [(imp (atom 3) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_59 :
    valid
      [(imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.two_rules (.tail _
    (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.use (.head _))))))))))))

theorem stage_60 :
    ¬valid
      [(imp (atom 2) bot)]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_61 :
    valid
      [(atom 8),
       (atom 9),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))

theorem stage_62 :
    ¬valid
      [(imp (atom 2) bot),
       (conj (conj (imp (atom 3) bot) (atom 8)) (conj (atom 9) (conj (imp (atom 2) bot) (atom 17))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_63 :
    valid
      [(imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))

theorem stage_64 :
    ¬valid
      [(imp (atom 2) bot),
       (atom 8),
       (atom 9),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_65 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_66 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot),
       (disj (atom 1) (imp (atom 1) bot))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.curry_rule (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _)))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_67 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot),
       (disj (atom 7) (imp (atom 7) bot))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.curry_rule (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.curry_rule
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.use
    (.head _))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.use (.head _)))))))))))))))))))

theorem stage_68 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot),
       (disj (atom 17) (imp (atom 17) bot))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.curry_rule (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.use (.head _)) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
    (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_69 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 9) (imp (atom 9) bot))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_70 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot),
       (imp (imp (imp (atom 17) bot) bot) (atom 17))]
      (atom 17) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.curry_rule (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))))))))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _))))))) (.use (.head _))))))))))))))))

theorem stage_71 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 7) bot) bot) (atom 7)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 9) bot) bot) (atom 9))]
      (atom 17) :=
  counter [7, 2, 0, 0, 0, 4, 0, 2, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem stage_72 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot)]
      (imp (imp (atom 17) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.curry_rule (.head _)
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))) (.head _) (.use (.head _))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))) (.head _) (.use (.head _))))))))))))))))))))

theorem stage_73 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_74 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_75 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (conj (conj (imp (atom 3) bot) (atom 8)) (conj (atom 9) (conj (imp (atom 2) bot) (atom 17))))]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_76 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head
    _)))))))))))))))

theorem stage_77 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_78 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_79 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_80 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      bot :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_81 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot),
       (imp (atom 2) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_82 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_83 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 7, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_84 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_85 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_86 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_87 :
    ¬valid
      [(atom 8),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_88 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 21 -/

theorem menu_1 :
    valid
      [(atom 8),
       (atom 9),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot)]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))))))))

theorem menu_2 :
    valid
      [(atom 8),
       (imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_3 :
    valid
      [(atom 9),
       (imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_4 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_5 :
    valid
      [(conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_6 :
    valid
      [(imp (atom 7) bot),
       (imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.use (.head _))))

theorem menu_7 :
    valid
      [(atom 8),
       (atom 9),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot),
       (imp (atom 2) bot)]
      (atom 17) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _ (.head _)))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _))))))))))))))

theorem menu_8 :
    valid
      [(imp (atom 2) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))

theorem menu_9 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 7) bot),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.cases_on_or (.head _) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _))))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))
    (.head _) (.use (.head _)))))))))))))

theorem menu_10 :
    valid
      [(conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.cases_on_or (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use (.head
    _)))))))))))))))

theorem menu_11 :
    valid
      [(imp (atom 0) bot),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (conj (atom 2) (atom 17))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.cases_on_or
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _)))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.use (.head _))))))))))))

theorem menu_12 :
    ¬valid
      [(atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_13 :
    ¬valid
      [(atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_14 :
    ¬valid
      [(atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_15 :
    ¬valid
      [(atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_16 :
    ¬valid
      [(atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_17 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17)))]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_18 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_19 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (imp (atom 7) bot)))) (imp (conj (atom 8) (conj
         (atom 9) (imp (atom 7) bot))) (atom 5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_20 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (atom 9))))) (imp (conj (atom 0)
         (conj (atom 7) (conj (atom 8) (atom 9)))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

theorem menu_21 :
    ¬valid
      [(imp (atom 3) bot),
       (atom 8),
       (atom 9),
       (atom 0),
       (conj (imp (atom 5) (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))))
         (imp (conj (atom 8) (conj (atom 9) (conj (imp (atom 7) bot) (imp (atom 2) bot)))) (atom
         5))),
       (conj (imp (atom 1) (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot)))))) (imp (conj (atom 0) (conj (atom 7) (conj (atom 8) (conj (atom 9) (imp (atom 2)
         bot))))) (atom 1))),
       (conj (imp (atom 17) (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1)))) (imp
         (disj (conj (atom 3) (imp (atom 2) bot)) (disj (atom 5) (atom 1))) (atom 17))),
       (imp (atom 2) bot)]
      (atom 17) :=
  counter [7, 6, 0, 0, 0, 0, 0, 6, 7, 7, 0, 0, 0, 0, 0, 0, 0, 6] rfl

end Tests.Persistence.Chamberlain
