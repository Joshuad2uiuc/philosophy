module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · SelfMembership (016)

A, B and C have designated diagonal subsets R, S and T. We track just the self-test at T, old
membership and equality with earlier candidates. These Boolean constraints are necessary tests,
without a universe of all subsets.

 0  a  R belongs to B
 1  b  S belongs to C
 2  c  R belongs to C
 3  d  T belongs to C
 4  e  T belongs to itself
 5  f  T equals R
 6  g  T equals S
 7  h  an old member X of B remains in C
 8  i  X is a subset of B
 9  j  R is a subset of B
-/

namespace Tests.Persistence.SelfMembership

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 42 -/

theorem stage_1 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))))]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_2 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))))]
      (conj (imp (atom 6) bot) (imp (atom 5) bot)) :=
  counter [7, 7, 0, 0, 0, 7, 0] rfl

theorem stage_3 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 7)]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_4 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 7)]
      (conj (imp (atom 6) bot) (imp (atom 5) bot)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 7] rfl

theorem stage_5 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 7),
       (imp (atom 0) (atom 2))]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_6 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 7),
       (imp (atom 0) (atom 2))]
      (conj (imp (atom 6) bot) (imp (atom 5) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _))))))))))))))))

theorem stage_7 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (imp (atom 0) (atom 2))]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_8 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (imp (atom 0) (atom 2))]
      (conj (imp (atom 6) bot) (imp (atom 5) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _)
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _))))))))))))))))

theorem stage_9 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2)))]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_10 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2)))]
      (conj (imp (atom 6) bot) (imp (atom 5) bot)) :=
  counter [7, 7, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_11 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2)))]
      (conj (imp (atom 5) bot) (atom 7)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9))]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_13 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9))]
      (conj (imp (atom 5) bot) (atom 7)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_14 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9)),
       (imp (atom 8) bot)]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_15 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9)),
       (imp (atom 8) bot)]
      (conj (imp (atom 5) bot) (atom 7)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9)),
       (imp (atom 8) bot)]
      (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (imp (atom 7) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))) (.intro_imp (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.use (.head _)))))))

theorem stage_17 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9))]
      (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (imp (atom 7) bot)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_18 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9))]
      (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7)) :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9)),
       (imp (atom 9) (atom 8))]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_20 :
    valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9)),
       (imp (atom 9) (atom 8))]
      (conj (conj (imp (atom 5) bot) (imp (atom 6) bot)) (atom 7)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _
    (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head _) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))

theorem stage_21 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 0),
       (atom 1)]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))))]
      (imp (atom 6) bot) :=
  counter [0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    ¬valid
      [(atom 0),
       (atom 1)]
      (imp (atom 6) bot) :=
  counter [7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (conj (atom 0) (conj (atom 1) (atom 2))) (conj (imp (atom 7) bot) (imp (atom 8) bot)))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (disj (conj (atom 2) (atom 5)) (conj (atom 1) (atom 6)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _)))))))))))))))

theorem stage_26 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 0),
       (atom 1),
       (atom 6)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))))))))))))

theorem stage_27 :
    valid
      [(atom 0),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 1)]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_28 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))))]
      (imp (atom 6) bot) :=
  counter [7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_29 :
    ¬valid
      [(atom 1)]
      (imp (atom 6) bot) :=
  counter [0, 7, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(atom 0),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (conj (atom 0) (conj (atom 1) (atom 2))) (conj (imp (atom 7) bot) (imp (atom 8) bot)))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    valid
      [(atom 0),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (disj (conj (atom 2) (atom 5)) (conj (atom 1) (atom 6)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))))))) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested (.head _) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))))))))

theorem stage_32 :
    valid
      [(atom 0),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 1),
       (atom 6)]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.nested (.head _) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))))))

theorem stage_33 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 1)]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))))))))))))

theorem stage_34 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 1),
       (atom 6)]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.use (.head _)))))))))))))

theorem stage_35 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0] rfl

theorem stage_36 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 7)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (atom 7),
       (imp (atom 0) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (imp (atom 0) (atom 2))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_39 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9)),
       (imp (atom 8) bot)]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(atom 0),
       (atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (conj (imp (atom 7) (atom 8)) (imp (atom 8) (atom 7))),
       (conj (imp (atom 2) (atom 9)) (imp (atom 9) (atom 2))),
       (imp (atom 0) (atom 9)),
       (imp (atom 9) (atom 8))]
      bot :=
  counter [7, 7, 7, 0, 0, 0, 0, 7, 7, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(atom 1),
       (conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1)))))]
      (imp (atom 6) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.head _)))) (.use (.head _))))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 4) (conj (atom 3) (imp (atom 4) bot))) (imp (conj (atom 3) (imp (atom 4) bot))
         (atom 4))),
       (conj (imp (atom 5) (conj (imp (atom 2) (atom 3)) (imp (atom 3) (atom 2)))) (imp (atom 6) (conj
         (imp (atom 1) (atom 3)) (imp (atom 3) (atom 1))))),
       (disj (conj (atom 2) (atom 5)) (conj (atom 1) (atom 6)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _))))))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail
    _ (.tail _ (.head _)))) (.use (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head
    _) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _)))))))))))))))

theorem menu_3 :
    valid
      [(atom 0),
       (imp (atom 0) (atom 9)),
       (imp (atom 8) bot),
       (imp (atom 9) (atom 8))]
      bot :=
  (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))

end Tests.Persistence.SelfMembership
