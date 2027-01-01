module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · AnomalousMonism (074)

Decisions A and B have distinct mental descriptions and each causes a distinct physical movement.
Both satisfy a common nonmental activation predicate. The candidate law says every activation
causes a movement. Its physical standing and the availability of finer descriptions are left open.
This tests the two decisions only.

 1  b  activation predicate biological
 5  f  physical cause available for each movement
15  p  activation predicate physical
17  r  physical marker distinguishes A within activations
18  s  physical marker distinguishes B within activations
20  u  each movement has a unique cause
23  x  A uniquely physically describable
24  y  B uniquely physically describable
-/

namespace Tests.Persistence.AnomalousMonism

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5)]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 1) (imp (atom 15) bot))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 1) (imp (atom 15) bot)),
       (atom 20)]
      (disj (atom 23) (atom 24)) :=
  (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.take_left (.use (.head _)))))))

theorem stage_5 :
    valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 1) (imp (atom 15) bot)),
       (atom 20)]
      (conj (atom 23) (atom 24)) :=
  (.both (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.use (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _) (.use (.tail _ (.head _))))))))

theorem stage_6 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 1) (imp (atom 15) bot))]
      (conj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1))]
      (conj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.take_left (.use (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right
    (.use (.head _)))))))))))

theorem stage_10 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (conj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_11 :
    valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.take_left (.use (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right
    (.use (.head _)))))))))))

theorem stage_12 :
    valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      (conj (atom 23) (atom 24)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules
    (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.two_rules (.tail _ (.tail _ (.head _))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head
    _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))))))))))))))

theorem stage_13 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (atom 1),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (atom 1),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      (conj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 1),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 1),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      (conj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (disj (atom 15) (atom 1)),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.head _)) (.head _) (.take_left (.use (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right (.use (.head _)))))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24)))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (conj (conj (conj (atom 1) (imp (atom 15) bot)) (atom 5)) (conj (imp (atom 23) bot) (imp (atom 24)
         bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (disj (atom 15) (atom 1)),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_23 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.step (.tail _ (.head _)) (.head _) (.take_left (.use (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.take_right (.use (.head _)))))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (conj (conj (conj (atom 1) (imp (atom 15) bot)) (atom 5)) (conj (imp (atom 23) bot) (imp (atom 24)
         bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_29 :
    valid
      [(conj (atom 1) (imp (atom 15) bot)),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (atom 5),
       (atom 20)]
      (disj (atom 23) (atom 24)) :=
  (.curry_rule (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.take_left (.use (.head _)))))))

theorem stage_30 :
    ¬valid
      [(conj (atom 1) (imp (atom 15) bot))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (atom 5),
       (atom 20)]
      (disj (atom 23) (atom 24)) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.take_left (.use (.head _)))))))

theorem stage_32 :
    ¬valid
      [(conj (atom 1) (imp (atom 15) bot)),
       (conj (conj (conj (atom 1) (imp (atom 15) bot)) (atom 5)) (conj (imp (atom 23) bot) (imp (atom 24)
         bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(conj (atom 1) (imp (atom 15) bot)),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))

theorem stage_34 :
    ¬valid
      [(conj (atom 1) (imp (atom 15) bot)),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (atom 5),
       (atom 20)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_35 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (disj (atom 15) (atom 1)),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.step (.tail _ (.head _)) (.head _) (.take_left (.use (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right (.use (.head _)))))))))))

theorem stage_36 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (conj (conj (conj (atom 1) (imp (atom 15) bot)) (atom 5)) (conj (imp (atom 23) bot) (imp (atom 24)
         bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _))))))

theorem stage_40 :
    ¬valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (disj (atom 15) (atom 1)),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 1) (imp (atom 15) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 1) (imp (atom 15) bot)),
       (atom 20)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 7] rfl

theorem stage_45 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_47 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0, 0, 7, 7] rfl

theorem stage_48 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 5),
       (atom 1),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(disj (atom 15) (atom 1)),
       (conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (imp (conj (atom 23) (atom 24)) (atom 5)),
       (atom 1),
       (disj (atom 17) (atom 18)),
       (imp (conj (atom 15) (disj (atom 23) (atom 24))) (conj (imp (atom 23) (atom 18)) (imp (atom 24)
         (atom 17))))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 6 -/

theorem menu_1 :
    valid
      [(imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (atom 5),
       (atom 20)]
      (disj (atom 23) (atom 24)) :=
  (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.take_left (.use (.head _)))))))

theorem menu_2 :
    valid
      [(imp (conj (atom 20) (atom 5)) (conj (atom 23) (atom 24))),
       (conj (atom 1) (imp (atom 15) bot)),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))))))

theorem menu_3 :
    valid
      [(atom 5),
       (conj (atom 1) (imp (atom 15) bot)),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))))))

theorem menu_4 :
    valid
      [(conj (atom 1) (imp (atom 15) bot)),
       (atom 20),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _))))))

theorem menu_5 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (conj (atom 15) (atom 1)),
       (disj (atom 17) (atom 18))]
      (disj (atom 23) (atom 24)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.take_left (.use (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right
    (.use (.head _)))))))))))

theorem menu_6 :
    valid
      [(conj (imp (conj (atom 15) (atom 17)) (atom 23)) (imp (conj (atom 15) (atom 18)) (atom 24))),
       (conj (conj (atom 15) (atom 17)) (imp (atom 23) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))))

end Tests.Persistence.AnomalousMonism
