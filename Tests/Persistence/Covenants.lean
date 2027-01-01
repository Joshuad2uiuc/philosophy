module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Covenants (089)

One exchange. Honor is weakly optimal. A tie also admits breach. Release means one proposed
fear-based excuse for the first mover only.

 0  a  delivery wins on average
 1  b  breach is a best reply
 4  e  effective protection against default is in place
 5  f  the supplier can invoke the fear excuse
 6  g  the warning gives prima facie grounds for fear before considering protection
13  n  adverse evidence emerged after agreement
15  p  both performances still lie ahead
19  t  penalty and lost support exactly match temptation
-/

namespace Tests.Persistence.Covenants

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 49 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (imp (atom 4) bot)))) (imp (conj (atom 15)
         (conj (atom 6) (imp (atom 4) bot))) (atom 5)))]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (imp (atom 4) bot)))) (imp (conj (atom 15)
         (conj (atom 6) (imp (atom 4) bot))) (atom 5))),
       (imp (atom 1) (atom 6))]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use
    (.head _)))))))))))

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6))]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (imp (atom 0) bot)]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (imp (atom 0) bot),
       (atom 13)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _)))))))))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_7 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (imp (atom 6) (atom 5)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.use
    (.head _)))))))))))

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (imp (atom 6) (atom 5)) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (imp (conj (atom 15) (atom 6)) (atom 5)) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.head _))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.head _)) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use
    (.head _))))))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (imp (conj (atom 15) (atom 6)) (atom 5)) :=
  counter [0, 7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_13 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (imp (atom 5) (atom 1)) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.use (.head _)))))

theorem stage_14 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (atom 5) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      (imp (atom 5) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (atom 0),
       (atom 13)]
      (atom 5) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (atom 0),
       (atom 13)]
      (imp (atom 5) (atom 1)) :=
  counter [7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0] rfl

theorem stage_18 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (atom 0),
       (atom 13)]
      (imp (atom 5) (conj (atom 13) (conj (atom 15) (imp (atom 4) bot)))) :=
  (.intro_imp (.both (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.both (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.unpack (.head
    _) (.use (.head _))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))))))))))))

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (atom 0)]
      (atom 5) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (atom 0)]
      (imp (atom 5) (conj (atom 13) (conj (atom 15) (imp (atom 4) bot)))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.use
    (.head _))))))) (.both (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail
    _ (.head _))) (.unpack (.head _) (.use (.head _))))) (.intro_imp (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head
    _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _))))))))))))

theorem stage_21 :
    valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (imp (atom 1) (atom 6)),
       (atom 13)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.head _) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head
    _)))))))))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5)))]
      (atom 5) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (imp (atom 1) (atom 6)),
       (atom 13)]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (conj (conj (atom 1) (atom 0)) (conj (atom 15) (imp (atom 13) bot)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (conj (atom 5) (imp (atom 13) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _)))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (imp (atom 1) (atom 6)),
       (atom 13)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (atom 13)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail
    _ (.tail _ (.head _))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _)))))))))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6))]
      (atom 5) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (atom 13)]
      (atom 5) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (conj (conj (atom 1) (atom 0)) (conj (atom 15) (imp (atom 13) bot)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (conj (atom 5) (imp (atom 13) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail
    _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _)))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (atom 13)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (atom 13)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head
    _)))))))))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6))]
      (atom 5) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (atom 13)]
      (atom 5) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (conj (conj (atom 1) (atom 0)) (conj (atom 15) (imp (atom 13) bot)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (conj (atom 5) (imp (atom 13) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.head _) (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (atom 13)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (imp (atom 4) bot)))) (imp (conj (atom 15)
         (conj (atom 6) (imp (atom 4) bot))) (atom 5)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (imp (atom 4) bot)))) (imp (conj (atom 15)
         (conj (atom 6) (imp (atom 4) bot))) (atom 5))),
       (imp (atom 1) (atom 6))]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (imp (atom 0) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (imp (atom 0) bot),
       (atom 13)]
      bot :=
  counter [0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 0) bot),
       (atom 13)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (atom 0),
       (atom 13)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (imp (atom 4) bot)))) (imp (conj (atom 15)
         (conj (atom 6) (imp (atom 4) bot))) (atom 5))),
       (imp (atom 1) (atom 6))]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use
    (.head _)))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 1) (atom 19)) (imp (atom 19) (atom 1))),
       (atom 19),
       (atom 15),
       (imp (atom 4) bot),
       (conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (imp (atom 1) (atom 6)),
       (atom 13)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 5) (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot))))) (imp
         (conj (atom 15) (conj (atom 6) (conj (atom 13) (imp (atom 4) bot)))) (atom 5))),
       (conj (atom 5) (imp (atom 13) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _)))))))))

end Tests.Persistence.Covenants
