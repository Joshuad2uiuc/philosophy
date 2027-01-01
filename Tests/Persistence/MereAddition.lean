module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · MereAddition (086)

Two assessors, two successive doublings. Excusing means denying strict loss. Rung verdicts concern
the reunited outcome after equalization. Overall loss requires both assessors to condemn the
endpoint. No interval or utility representation.

 0  a  first excuses addition one
 1  b  second excuses addition one
 2  c  first excuses addition two
 3  d  second excuses addition two
 4  e  first excuses rung one
 5  f  second excuses rung one
 6  g  first excuses rung two
 7  h  second excuses rung two
 8  i  first excuses endpoint
 9  j  second excuses endpoint
-/

namespace Tests.Persistence.MereAddition

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 40 -/

theorem stage_1 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7))))]
      (disj (atom 8) (atom 9)) :=
  counter [7, 0, 7, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8))]
      (disj (atom 8) (atom 9)) :=
  counter [0, 7, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9))]
      (disj (atom 8) (atom 9)) :=
  counter [0, 7, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3))]
      (disj (atom 8) (atom 9)) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      (disj (atom 8) (atom 9)) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      (conj (imp (atom 8) bot) (imp (atom 9) bot)) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 7, 0] rfl

theorem stage_7 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      (disj (atom 8) (atom 9)) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      (conj (imp (atom 8) bot) (imp (atom 9) bot)) :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 7, 0] rfl

theorem stage_9 :
    valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      (conj (conj (atom 4) (atom 7)) (conj (imp (atom 5) bot) (imp (atom 6) bot))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))))) (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))

theorem stage_10 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      (conj (conj (atom 4) (atom 7)) (conj (imp (atom 5) bot) (imp (atom 6) bot))) :=
  counter [7, 0, 0, 7, 7, 0, 7, 7, 7, 0] rfl

theorem stage_11 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3))]
      (conj (conj (atom 4) (atom 7)) (conj (imp (atom 5) bot) (imp (atom 6) bot))) :=
  counter [7, 0, 0, 7, 7, 0, 7, 7, 7, 0] rfl

theorem stage_12 :
    valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.take_left (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))) (.take_right (.use (.head _)))))))))))))))))

theorem stage_13 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (conj (conj (atom 4) (atom 7)) (conj (imp (atom 5) bot) (imp (atom 6) bot))) :=
  counter [7, 0, 7, 7, 7, 0, 7, 7, 7, 0] rfl

theorem stage_14 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (conj (atom 0) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  counter [7, 7, 0, 7, 7, 7, 0, 7, 0, 0] rfl

theorem stage_15 :
    valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (conj (atom 0) (atom 3)),
       (conj (atom 0) (atom 2))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.take_left (.use (.head _))))))))))))

theorem stage_16 :
    valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (conj (atom 0) (atom 2))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.take_left (.use (.head _))))))))))))

theorem stage_17 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_left
    (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.take_left (.use (.head _)))))) (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.take_right (.use (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.take_left (.use (.head _))))))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.take_right (.use (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.take_right (.use (.head _))))))))))))))

theorem stage_18 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9))]
      (disj (atom 8) (atom 9)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (atom 3))) (conj (imp
         (atom 8) bot) (imp (atom 9) bot)))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_21 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (conj (imp (atom 8) bot) (imp (atom
         9) bot)))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))))))))))))

theorem stage_22 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_23 :
    valid
      [(disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.take_left (.use (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.take_right (.use (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.take_left (.use (.head _)))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.take_right (.use (.head _)))))))))))))))

theorem stage_24 :
    ¬valid
      [(disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9))]
      (disj (atom 8) (atom 9)) :=
  counter [0, 0, 7, 0, 0, 0, 7, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (conj (conj (atom 0) (imp (atom 1) bot)) (conj (imp (atom 2) bot) (atom 3))) (conj (imp
         (atom 8) bot) (imp (atom 9) bot)))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_27 :
    valid
      [(disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (conj (imp (atom 8) bot) (imp (atom
         9) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.use (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.use (.head _)))))))))))))))))

theorem stage_28 :
    ¬valid
      [(disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_29 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.take_left (.use (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.take_right (.use (.head _))))))))))))))

theorem stage_30 :
    ¬valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_31 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7))))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 7, 0] rfl

theorem stage_32 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8))]
      bot :=
  counter [0, 7, 7, 0, 0, 7, 7, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9))]
      bot :=
  counter [0, 7, 7, 0, 0, 7, 7, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (conj (imp (atom 5) bot) (imp (atom 6) bot))]
      bot :=
  counter [7, 0, 0, 7, 7, 0, 0, 7, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (atom 0) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 0, 7, 7, 7, 0, 7, 7, 7, 0] rfl

theorem stage_38 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (conj (atom 0) (atom 3)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      bot :=
  counter [7, 7, 0, 7, 7, 7, 0, 7, 0] rfl

theorem stage_39 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (conj (atom 0) (atom 3)),
       (conj (atom 0) (atom 2))]
      bot :=
  counter [7, 0, 7, 7, 7, 0, 7, 7, 7] rfl

theorem stage_40 :
    ¬valid
      [(disj (atom 0) (atom 1)),
       (disj (atom 2) (atom 3)),
       (conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (conj (atom 0) (atom 2))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 7, 0, 7] rfl

/- Assumption menu certificates · 7 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      bot :=
  (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 1) bot) (imp (atom 2) bot)),
       (conj (atom 0) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.head _)) (.use (.head _)))))

theorem menu_3 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _))))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))

theorem menu_4 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (conj (imp (atom 5) bot) (imp (atom 6) bot)),
       (conj (atom 0) (atom 2))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))))))

theorem menu_5 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (conj (atom 0) (atom 2))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.take_left (.use (.head
    _))))))))))))

theorem menu_6 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3)))]
      (disj (atom 8) (atom 9)) :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _)))
    (.take_left (.use (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.take_right (.use (.head _))))))))))))))

theorem menu_7 :
    valid
      [(conj (conj (imp (atom 0) (atom 4)) (imp (atom 1) (atom 5))) (conj (imp (atom 2) (atom 6)) (imp
         (atom 3) (atom 7)))),
       (imp (conj (atom 4) (atom 6)) (atom 8)),
       (imp (conj (atom 5) (atom 7)) (atom 9)),
       (conj (disj (conj (atom 0) (atom 2)) (conj (atom 1) (atom 3))) (conj (imp (atom 8) bot) (imp (atom
         9) bot)))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))))))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))))))))))))

end Tests.Persistence.MereAddition
