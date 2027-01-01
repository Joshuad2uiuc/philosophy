module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Underdetermination (066)

Controls receive known zero inputs. Four alternating control and signal readings are 0100. Wiring
is fixed across probes unless a final change is specified. Each error flips one bit. An optional
fifth signal reads zero. No statistical independence is assumed.

 0  a  first control error
 1  b  first signal error
 2  c  second control error
 3  d  second signal error
 4  e  third signal error
 5  f  last signal wiring reversed
17  r  initial wiring reversed
18  s  signal present
-/

namespace Tests.Persistence.Underdetermination

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 53 -/

theorem stage_1 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot))]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot))]
      (imp (atom 17) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _)))))))))))))))

theorem stage_3 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) bot)]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) bot)]
      (imp (atom 17) bot) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) bot)]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) bot)]
      (imp (atom 17) bot) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)]
      (imp (atom 17) bot) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)]
      (conj (imp (atom 18) bot) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)]
      (conj (imp (atom 18) bot) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      (conj (imp (atom 18) bot) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_15 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      (conj (imp (atom 18) bot) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.head _)) (.two_rules (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))))))))))

theorem stage_17 :
    valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      (conj (imp (atom 18) bot) (imp (atom 17) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.head _)) (.two_rules (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))))))))) (.intro_imp (.unpack (.tail
    _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))))))))))))))

theorem stage_18 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      (conj (imp (atom 18) bot) (imp (atom 17) bot)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      (conj (conj (imp (atom 18) bot) (atom 1)) (imp (atom 3) bot)) :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_21 :
    valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.use (.head _)))))) (.step (.tail _
    (.head _)) (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))))))))))))))))

theorem stage_22 :
    valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot)]
      (conj (conj (imp (atom 18) bot) (atom 1)) (imp (atom 3) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.use (.head _)))))) (.step
    (.tail _ (.head _)) (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.intro_imp (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _)))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.two_rules
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.absurd (.head _))))))))) (.use (.head _)))))))))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _)) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.intro_imp (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))))) (.head _) (.absurd (.head
    _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))))))))))))) (.head _) (.absurd (.head _))))) (.nested (.tail _
    (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.absurd (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.use (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.two_rules (.head _)
    (.two_rules (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use
    (.head _)))))))))))))))))))))))))

theorem stage_23 :
    valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))) (.head _) (.use (.head _)))))) (.step (.tail _
    (.head _)) (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))))

theorem stage_24 :
    ¬valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3))))]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    ¬valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (atom 18) (imp (atom 17) bot)) (conj (conj (atom 3) (imp (atom 1) bot)) (conj (imp
         (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (imp (atom 18) bot) (imp (atom 17) bot)) (conj (conj (atom 1) (imp (atom 3) bot))
         (conj (imp (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot),
       (atom 18)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _)) (.head _)
    (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))))))

theorem stage_29 :
    valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5))),
       (imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.use (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.two_rules (.head _) (.two_rules
    (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.head _) (.use (.head _))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      [(conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5))),
       (imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_32 :
    ¬valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (conj (atom 18) (imp (atom 17) bot)) (conj (conj (atom 3) (imp (atom 1) bot)) (conj (imp
         (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    ¬valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (conj (imp (atom 18) bot) (imp (atom 17) bot)) (conj (conj (atom 1) (imp (atom 3) bot))
         (conj (imp (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5))),
       (imp (atom 5) bot),
       (atom 18)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.use (.head
    _)))))) (.step (.tail _ (.head _)) (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head
    _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (.head _) (.use (.head _))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))))))))))

theorem stage_35 :
    valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.use (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.two_rules (.head _)
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_36 :
    ¬valid
      []
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(conj (conj (atom 18) (imp (atom 17) bot)) (conj (conj (atom 3) (imp (atom 1) bot)) (conj (imp
         (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(conj (conj (imp (atom 18) bot) (imp (atom 17) bot)) (conj (conj (atom 1) (imp (atom 3) bot))
         (conj (imp (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot),
       (atom 18)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.use
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.two_rules (.head _)
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _))))))))))))))))

theorem stage_40 :
    ¬valid
      [(imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (conj (atom 18) (imp (atom 17) bot)) (conj (conj (atom 3) (imp (atom 1) bot)) (conj (imp
         (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (conj (imp (atom 18) bot) (imp (atom 17) bot)) (conj (conj (atom 1) (imp (atom 3) bot))
         (conj (imp (atom 0) bot) (imp (atom 2) bot))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot),
       (atom 18)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))) (.head _) (.use (.head _)))))) (.step (.tail _ (.head _)) (.head _)
    (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.use (.head _)))))))))))))))

theorem stage_44 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp (conj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (conj (atom 0) (atom 1)) (conj (atom 2) (atom 3))) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (imp (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (imp (atom 5) bot)]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _)
    (.use (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.two_rules (.head _)
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.use (.head _)))))))))))))))))

theorem menu_2 :
    valid
      [(conj (conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))) (conj (imp (atom 2) (atom 17)) (imp
         (atom 17) (atom 2)))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail
    _ (.head _)) (.two_rules (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.two_rules (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.two_rules (.head _) (.two_rules (.tail _ (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 0) (atom 17)) (imp (atom 17) (atom 0))),
       (conj (conj (imp (atom 1) (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18)))) (imp (conj
         (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) (atom 1))) (conj (imp (atom 3) (imp
         (conj (imp (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot)) (imp (imp (conj (imp
         (atom 18) (atom 17)) (imp (atom 17) (atom 18))) bot) (atom 3)))),
       (conj (conj (conj (imp (conj (atom 0) (atom 1)) bot) (imp (conj (atom 2) (atom 3)) bot)) (imp
         (conj (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3))) bot)) (imp (conj (atom 4) (disj
         (disj (atom 0) (atom 1)) (disj (atom 2) (atom 3)))) bot)),
       (conj (imp (atom 4) (imp (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot)) (imp (imp
         (conj (imp (atom 18) (atom 5)) (imp (atom 5) (atom 18))) bot) (atom 4))),
       (conj (imp (atom 5) (atom 17)) (imp (atom 17) (atom 5)))]
      (imp (atom 18) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head
    _))) (.two_rules (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.tail _ (.tail _ (.head _))) (.two_rules (.tail _ (.head _)) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.use (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.two_rules (.head _)
    (.two_rules (.tail _ (.head _)) (.two_rules (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))))))) (.intro_imp (.unpack (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))))))))))))))))))))))

end Tests.Persistence.Underdetermination
