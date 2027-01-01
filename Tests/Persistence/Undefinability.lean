module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Undefinability (055)

One true and one false lower sentence are answered correctly throughout. D and E are distinct
padded diagonals outside that language. Undefined returns carry dormant bits. The partial-policy
test propagates a gap through negation.

 0  a  test accepts true lower sentence
 1  b  test accepts false lower sentence
 2  c  defined on D
 3  d  defined on E
 4  e  test says yes on D if defined
 5  f  test says yes on E if defined
 6  g  D is true if defined
 7  h  E is true if defined
-/

namespace Tests.Persistence.Undefinability

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 45 -/

theorem stage_1 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))) (.both (.unpack
    (.tail _ (.tail _ (.head _))) (.use (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_2 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 7, 7, 7, 0, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4)))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 7, 7, 7, 0, 0] rfl

theorem stage_4 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4)))]
      (conj (conj (atom 2) (atom 3)) (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _
    (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head _))))))))))))))

theorem stage_5 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 7, 0, 7, 7, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4))))]
      (conj (conj (atom 2) (atom 3)) (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))) :=
  counter [7, 0, 7, 7, 0, 7, 7, 0] rfl

theorem stage_7 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4))))]
      (conj (conj (atom 2) (atom 3)) (imp (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))
      bot)) :=
  (.both (.use (.tail _ (.tail _ (.head _)))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))))))))))))))

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4))))]
      (conj (conj (atom 2) (atom 3)) (imp (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))
      bot)) :=
  counter [7, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))) (imp (atom 3) (conj
         (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))) (imp (atom 3) (conj
         (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))))]
      (conj (conj (atom 2) (atom 3)) (imp (conj (imp (atom 6) (atom 7)) (imp (atom 7) (atom 6)))
      bot)) :=
  counter [7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_12 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))) (imp (atom 3) (conj
         (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))))]
      (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_13 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0] rfl

theorem stage_14 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))))]
      (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7))) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (atom 2),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_18 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (atom 2),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      (conj (imp (atom 2) (atom 6)) (imp (atom 3) (atom 7))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))))) (.intro_imp (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.unpack (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.use (.head _)))))) (.use (.head _)))))))))))))))

theorem stage_19 :
    valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3)),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))) (.both (.unpack (.tail
    _ (.tail _ (.head _))) (.use (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7)))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3)),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom
         5) bot))))]
      bot :=
  counter [7, 0, 7, 7, 7, 0, 0, 7] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (conj (imp (atom 4) (atom 6)) (imp (atom 6) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head
    _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3)),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      bot :=
  counter [7, 0, 7, 7, 0, 0, 7, 7] rfl

theorem stage_25 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7)))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (atom 2) (atom 3)),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [0, 0, 7, 7, 0, 0, 0, 0] rfl

theorem stage_27 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom
         5) bot))))]
      bot :=
  counter [7, 0, 7, 7, 7, 0, 0, 7] rfl

theorem stage_28 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (conj (imp (atom 4) (atom 6)) (imp (atom 6) (atom 4))))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail
    _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      bot :=
  counter [7, 0, 7, 7, 0, 0, 7, 7] rfl

theorem stage_30 :
    valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))) (.unpack (.head
    _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _
    (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))) (.both
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.tail _ (.head _)))) (.unpack (.head
    _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _))))) (.use
    (.head _))))))))))))

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 7, 0, 0, 0, 0] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5)))),
       (conj (conj (atom 0) (imp (atom 1) bot)) (conj (conj (atom 2) (atom 3)) (conj (atom 4) (imp (atom
         5) bot))))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _)))))))))))))

theorem stage_34 :
    valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5)))),
       (conj (atom 2) (conj (imp (atom 4) (atom 6)) (imp (atom 6) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.head _)) (.use (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.use (.head _)))))))))))))))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 7, 7, 0, 0, 7, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  counter [7, 0, 7, 7, 7, 7, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 0) (imp (atom 1) bot)),
       (conj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 7, 7, 7, 7, 0, 0] rfl

theorem stage_38 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3))]
      bot :=
  counter [7, 0, 7, 7, 7, 7, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4)))]
      bot :=
  counter [7, 0, 7, 7, 7, 7, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4))))]
      bot :=
  counter [7, 0, 7, 7, 0, 7, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4))))]
      bot :=
  counter [7, 0, 7, 0, 7, 0, 0, 0] rfl

theorem stage_42 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (conj (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))) (imp (atom 3) (conj
         (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 7, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (disj (atom 2) (atom 3)),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0] rfl

theorem stage_45 :
    ¬valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (atom 2),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 7, 0] rfl

/- Assumption menu certificates · 5 -/

theorem menu_1 :
    valid
      [(conj (atom 2) (atom 3)),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (imp (atom 5) bot)) (imp (imp (atom 5) bot)
         (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      bot :=
  (.unpack (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.tail _ (.tail _
    (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.step (.tail _ (.head _)) (.head _) (.use (.head
    _)))))))))))))))

theorem menu_2 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (conj (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4))) (conj (imp (atom 5) (atom 1)) (imp
         (atom 1) (atom 5))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.tail _
    (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))) (.both (.unpack
    (.tail _ (.tail _ (.head _))) (.use (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _))))))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (conj (imp (atom 4) (atom 6)) (imp (atom 6) (atom 4))))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.head _) (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head
    _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head
    _)) (.step (.head _) (.tail _ (.head _)) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.use (.head _))))))))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (conj (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))) (imp (atom 3) (conj
         (imp (atom 5) (atom 1)) (imp (atom 1) (atom 5)))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _)))
    (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))) (.both (.unpack
    (.tail _ (.tail _ (.head _))) (.use (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail
    _ (.head _))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))))))))

theorem menu_5 :
    valid
      [(conj (atom 0) (imp (atom 1) bot)),
       (conj (imp (atom 2) (conj (imp (atom 6) (imp (atom 4) bot)) (imp (imp (atom 4) bot) (atom 6))))
         (imp (atom 3) (conj (imp (atom 7) (imp (atom 5) bot)) (imp (imp (atom 5) bot) (atom
         7))))),
       (conj (atom 2) (atom 3)),
       (imp (atom 2) (conj (imp (atom 4) (atom 1)) (imp (atom 1) (atom 4)))),
       (imp (conj (atom 2) (atom 3)) (conj (imp (atom 4) (atom 5)) (imp (atom 5) (atom 4))))]
      (conj (conj (atom 2) (atom 6)) (conj (atom 3) (atom 7))) :=
  (.both (.both (.unpack (.tail _ (.tail _ (.head _))) (.use (.head _))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.head _))) (.nested (.tail _ (.head _)) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.head _) (.use (.head _))))) (.use (.head _))))))))))) (.both (.unpack (.tail _ (.tail _
    (.head _))) (.use (.tail _ (.head _)))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.head _) (.use
    (.head _)))))) (.use (.head _))))))))))))))))

end Tests.Persistence.Undefinability
