module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Ressentiment (100)

One recipient initially inclined to strike an outsider. Compare public restraint under possible
threat with restraint after its removal. A captive remains unable to strike. An independent
deterrent is inert until step 4. The complete rival account applies it to both occasions at step
5.

 0  a  recipient is able to strike
 2  c  external threat deters striking if able
 3  d  an independent reason deters striking
 8  i  recipient adopts the condemnation of that impulse
12  m  recipient takes the condemned portrait to describe their own impulse
17  r  recipient refrains in public
18  s  recipient refrains after the threat is removed
21  v  recipient accepts the critic as a moral authority
-/

namespace Tests.Persistence.Ressentiment

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 54 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17)]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0)]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21)]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_4 :
    valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18)]
      (atom 8) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.absurd (.head _))) (.use (.head _)))))

theorem stage_5 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18)]
      (atom 8) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18)]
      (atom 8) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18),
       (imp (atom 2) bot)]
      (atom 8) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (atom 8) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.absurd (.head _)))
    (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.absurd (.head _))))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 21),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (atom 8) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 21),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (imp (conj (atom 0) (atom 18)) (atom 12)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.absurd (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.unpack (.head _) (.use (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))
    (.head _) (.absurd (.head _)))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (atom 8) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_12 :
    valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (imp (conj (atom 0) (atom 18)) (atom 12)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.absurd (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.unpack (.head _) (.use (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.absurd
    (.head _)))))))))))

theorem stage_13 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (atom 8) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (imp (conj (atom 0) (atom 18)) (atom 12)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.absurd (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.unpack (.head _) (.use (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.absurd (.head _))))))))))

theorem stage_15 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 3) bot)]
      (atom 8) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_16 :
    valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 3) bot)]
      (imp (conj (atom 0) (atom 18)) (atom 12)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.unpack (.head _) (.use (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.absurd (.head _)))))))))

theorem stage_17 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (imp (atom 3) bot)]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (imp (atom 3) bot)]
      (imp (conj (atom 0) (atom 18)) (atom 12)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.cases_on_or (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.absurd (.head _))) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.unpack (.head _) (.use (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.absurd (.head _)))))))))

theorem stage_19 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (imp (atom 3) bot)]
      (imp (conj (atom 0) (atom 17)) (atom 8)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (imp (atom 3) bot)]
      (imp (conj (atom 17) (imp (atom 18) bot)) (conj (atom 2) (imp (atom 8) bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.two_rules (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.two_rules (.tail _ (.head _)) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.absurd (.head _)))) (.cases_on_or (.head _) (.use (.head _))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.absurd (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.head _) (.absurd (.head
    _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _))))
    (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))))

theorem stage_21 :
    valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (atom 17),
       (atom 0),
       (atom 18)]
      (atom 8) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _))) (.use (.head
    _)))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18)))]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (atom 17),
       (atom 0),
       (atom 18)]
      (atom 8) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (conj (atom 0) (atom 2)) (conj (atom 17) (imp (atom 8) bot)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (atom 8) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (atom 17),
       (atom 0),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_27 :
    valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (atom 18)]
      (atom 8) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd (.head _))) (.use (.head _)))))

theorem stage_28 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18)))]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(atom 17),
       (atom 0),
       (atom 18)]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7] rfl

theorem stage_30 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (conj (atom 0) (atom 2)) (conj (atom 17) (imp (atom 8) bot)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (atom 8) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))))

theorem stage_32 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 0),
       (atom 18)]
      (atom 8) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.absurd (.head _))) (.use (.head _)))))

theorem stage_34 :
    ¬valid
      [(atom 0),
       (atom 18)]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 0),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (imp (atom 2) bot)]
      (atom 8) :=
  (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.absurd (.head _))) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))) (.use (.head _))))))

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18)))]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(atom 17),
       (atom 0),
       (imp (atom 2) bot)]
      (atom 8) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (conj (atom 0) (atom 2)) (conj (atom 17) (imp (atom 8) bot)))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (atom 8) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.use (.head _)))))))

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18)]
      bot :=
  counter [7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 0),
       (atom 21),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 21),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 8) (conj (atom 21) (atom 12))) (imp (conj (atom 21) (atom 12)) (atom 8))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_52 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (atom 18),
       (imp (atom 3) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(imp (atom 8) (conj (atom 21) (atom 12))),
       (conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 17),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 7 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (atom 0),
       (atom 18)]
      (atom 8) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.absurd (.head _))) (.use (.head _)))))

theorem menu_2 :
    valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (atom 8))) (imp (disj (imp (atom 0) bot) (atom 8))
         (atom 18))),
       (conj (atom 8) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(atom 18),
       (conj (atom 8) (imp (atom 18) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.use
    (.head _))))

theorem menu_4 :
    valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (atom 0),
       (atom 18),
       (imp (atom 3) bot)]
      (atom 8) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.absurd (.head _))) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd
    (.head _)))))))

theorem menu_5 :
    valid
      [(conj (imp (atom 18) (disj (imp (atom 0) bot) (disj (atom 8) (atom 3)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 8) (atom 3))) (atom 18))),
       (conj (atom 8) (imp (atom 18) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.head _)))) (.two_rules (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.head _) (.use (.head _))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (atom 8)))) (imp (disj (imp (atom 0)
         bot) (disj (atom 2) (atom 8))) (atom 17))),
       (atom 17),
       (atom 0),
       (imp (atom 2) bot)]
      (atom 8) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.absurd (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd (.head _))) (.use (.head
    _))))))

theorem menu_7 :
    valid
      [(conj (imp (atom 17) (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3))))) (imp
         (disj (imp (atom 0) bot) (disj (atom 2) (disj (atom 8) (atom 3)))) (atom 17))),
       (atom 17),
       (atom 0),
       (imp (atom 2) bot),
       (imp (atom 3) bot)]
      (atom 8) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.absurd (.head _))) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.absurd (.head _))) (.cases_on_or
    (.head _) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))))))))

end Tests.Persistence.Ressentiment
