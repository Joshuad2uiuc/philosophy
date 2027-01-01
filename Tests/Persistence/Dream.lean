module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Dream (014)

Start with two waking hearths, a newly mentioned fireless scene visibly unlike them, and one
fireless dream. Actual truth and belief persist. Only the dream could be a matching error.

 0  a  unlike scene attended
 3  d  new tactile evidence distinguishes dream
 4  e  dream matches full evidence
 5  f  fire attribution survives
12  m  dream matches original appearance
17  r  unlike scene resembles the dream in a salient respect
18  s  dream directly discussed
21  v  dream relevant
-/

namespace Tests.Persistence.Dream

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 57 -/

theorem stage_1 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (atom 18)) (imp (atom 18) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _)))))) (.use (.head _))))))

theorem stage_2 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (atom 18)) (imp (atom 18) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use
    (.head _)))))) (.use (.head _))))))

theorem stage_3 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17)]
      (atom 5) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17)]
      (atom 5) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_5 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17),
       (atom 3)]
      (atom 5) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))))) (.use (.head _))))))) (.use (.head _)))))

theorem stage_6 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17),
       (atom 3)]
      (imp (atom 21) bot) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_7 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 3)]
      (atom 5) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.use (.head _))))))) (.use (.head _)))))

theorem stage_8 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 3)]
      (imp (atom 21) bot) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 3)]
      (atom 5) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))) (.use (.head _))))))) (.use (.head _)))))

theorem stage_10 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 3)]
      (imp (atom 21) bot) :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (imp (atom 21) bot) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (conj (imp (atom 5) (atom 3)) (imp (atom 3) (atom 5))) :=
  counter [7, 0, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_14 :
    valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (disj (atom 3) (imp (atom 3) bot))]
      (conj (imp (atom 5) (atom 3)) (imp (atom 3) (atom 5))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.absurd (.head _))))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.unpack
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))))))) (.use
    (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.absurd (.head _))))))))

theorem stage_15 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 21) (imp (atom 21) bot))]
      (conj (imp (atom 5) (atom 3)) (imp (atom 3) (atom 5))) :=
  counter [7, 0, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_16 :
    valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (imp (imp (imp (atom 3) bot) bot) (atom 3))]
      (conj (imp (atom 5) (atom 3)) (imp (atom 3) (atom 5))) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.head _)) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.use (.head _))))) (.use (.head _))))))))))))))) (.intro_imp (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))) (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.use (.head _))))))) (.use (.head _))))))))

theorem stage_17 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 21) bot) bot) (atom 21))]
      (conj (imp (atom 5) (atom 3)) (imp (atom 3) (atom 5))) :=
  counter [7, 0, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_18 :
    valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (imp (imp (conj (imp (atom 5) (atom 3)) (imp (atom 3) (atom 5))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _ (.head _)) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.head _) (.curry_rule (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.absurd (.head _))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))) (.use (.head _)))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.absurd (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))))))))))))))))

theorem stage_19 :
    ¬valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_20 :
    ¬valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (conj (imp (atom 5) (atom 3)) (imp (atom 3) (atom 5))) :=
  counter [7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    ¬valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot))) (imp
      (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 6] rfl

theorem stage_22 :
    valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (disj (atom 21) (imp (atom 21) bot))]
      (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot))) (imp
      (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.cases_on_or
    (.head _) (.take_left (.use (.head _))) (.unpack (.head _) (.take_right (.use (.tail _ (.head
    _))))))) (.take_left (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.absurd
    (.head _)))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))
    (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))))))))))))

theorem stage_23 :
    valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot))) (imp
      (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.take_right (.use (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.take_left (.use (.head _))) (.take_left (.nested (.tail _ (.tail _ (.tail _
    (.head _)))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _)))))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd
    (.head _))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))
    (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.use (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step
    (.tail _ (.head _)) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.use (.head _)))))))))))))))))))))

theorem stage_24 :
    ¬valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 18) (imp (atom 18) bot))]
      (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot))) (imp
      (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 6] rfl

theorem stage_25 :
    ¬valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 4) (imp (atom 4) bot)),
       (disj (atom 5) (imp (atom 5) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 17) (imp (atom 17) bot))]
      (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot))) (imp
      (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 6, 0, 0, 6] rfl

theorem stage_26 :
    valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (imp (imp (imp (atom 21) bot) bot) (atom 21))]
      (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot))) (imp
      (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) :=
  (.both (.intro_imp (.both (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head
    _) (.cases_on_or (.head _) (.take_left (.use (.head _))) (.unpack (.head _) (.take_right (.use
    (.tail _ (.head _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.nested (.tail _ (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))))))
    (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.head _))) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.head _))))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))))))))))))))))))))

theorem stage_27 :
    ¬valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 4) bot) bot) (atom 4)),
       (imp (imp (imp (atom 5) bot) bot) (atom 5)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18))]
      (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot))) (imp
      (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 4, 2, 0, 0, 6] rfl

theorem stage_28 :
    valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (imp (imp (conj (imp (imp (atom 5) bot) (conj (disj (atom 18) (atom 17)) (imp (atom 3)
      bot))) (imp (conj (disj (atom 18) (atom 17)) (imp (atom 3) bot)) (imp (atom 5) bot))) bot)
      bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.nested (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.intro_imp (.both (.take_left
    (.use (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.nested (.head _) (.intro_imp (.intro_imp (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _)))))))) (.use (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (.intro_imp (.both
    (.take_right (.use (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.nested (.head _)
    (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))))))) (.head _) (.curry_rule (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _)))))))) (.use (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.curry_rule (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.both (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.absurd (.head _))) (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _
    (.head _))) (.intro_imp (.intro_imp (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))) (.use (.head
    _)))) (.nested (.tail _ (.head _)) (.intro_imp (.intro_imp (.unpack (.tail _ (.head _))
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))) (.use
    (.head _))))))))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot))]
      (atom 5) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_30 :
    ¬valid
      [(atom 12),
       (conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (atom 18)) (imp (atom 18) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_31 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (conj (conj (imp (atom 18) bot) (conj (atom 0) (atom 17))) (conj (atom 4) (imp (atom 5) bot)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_32 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (conj (conj (atom 18) (atom 4)) (atom 5))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))

theorem stage_33 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (atom 18)) (imp (atom 18) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      bot :=
  counter [7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12)]
      (atom 5) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (atom 18)) (imp (atom 18) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  counter [0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (conj (imp (atom 18) bot) (conj (atom 0) (atom 17))) (conj (atom 4) (imp (atom 5) bot)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_37 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (conj (atom 18) (atom 4)) (atom 5))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head
    _))))))

theorem stage_38 :
    valid
      [(conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (atom 3)]
      (atom 5) :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)))))))
    (.use (.head _)))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (atom 3)]
      (atom 5) :=
  counter [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (conj (imp (atom 18) bot) (conj (atom 0) (atom 17))) (conj (atom 4) (imp (atom 5) bot)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_42 :
    valid
      [(conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (conj (atom 18) (atom 4)) (atom 5))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (atom 3)]
      bot :=
  counter [0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    valid
      [(conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (atom 3)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _
    (.head _)) (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head
    _))))))) (.use (.head _)))))

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (atom 3)]
      (atom 5) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (conj (imp (atom 18) bot) (conj (atom 0) (atom 17))) (conj (atom 4) (imp (atom 5) bot)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_48 :
    valid
      [(conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (conj (atom 18) (atom 4)) (atom 5))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.two_rules (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _
    (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.tail _ (.head _)) (.head _) (.use (.head _))))))))))))))))))

theorem stage_49 :
    ¬valid
      [(conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (atom 3)]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (atom 18)) (imp (atom 18) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (atom 12)) (imp (atom 12) (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_52 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_53 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 17),
       (atom 3)]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 7] rfl

theorem stage_54 :
    ¬valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 3)]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 3)]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_56 :
    ¬valid
      [(conj (atom 0) (atom 18)),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      bot :=
  counter [7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 7] rfl

theorem stage_57 :
    ¬valid
      [(atom 0),
       (atom 12),
       (conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      bot :=
  counter [7, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 4 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 4) (conj (atom 12) (imp (atom 3) bot))) (imp (conj (atom 12) (imp (atom 3) bot))
         (atom 4))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (atom 3)]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.head _))
    (.intro_imp (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _))))))) (.use (.head _)))))

theorem menu_2 :
    valid
      [(conj (imp (atom 21) (disj (atom 18) (conj (atom 0) (atom 17)))) (imp (disj (atom 18) (conj (atom
         0) (atom 17))) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5))),
       (conj (conj (atom 18) (atom 4)) (atom 5))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.two_rules (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.head _)))) (.step (.head _) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.use (.head _))))))))))))

theorem menu_3 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (conj (imp (atom 21) (atom 18)) (imp (atom 18) (atom 21))),
       (conj (imp (atom 5) (imp (conj (atom 21) (atom 4)) bot)) (imp (imp (conj (atom 21) (atom 4)) bot)
         (atom 5)))]
      (atom 5) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.use (.head _)))))) (.use (.head
    _))))))

theorem menu_4 :
    valid
      [(conj (atom 0) (imp (atom 18) bot)),
       (conj (conj (atom 18) (atom 4)) (atom 5))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))

end Tests.Persistence.Dream
