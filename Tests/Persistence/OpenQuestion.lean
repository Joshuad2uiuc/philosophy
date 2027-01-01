module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · OpenQuestion (082)

Two fresh suppositions share descriptive bits x and y. The old rule approves when those bits
agree. A proposed third question asks about coercion. Empirical admission is a separate
restriction on the pair.

 9  j  first judged good
10  k  second judged good
15  p  first coerced
16  q  second coerced
17  r  both admitted as actual possibilities
23  x  both acts desired
24  y  both endorsed on reflection
-/

namespace Tests.Persistence.OpenQuestion

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 42 -/

theorem stage_1 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot)]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (atom 24)]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (atom 24)]
      (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_5 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_6 :
    valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      (imp (atom 17) bot) :=
  (.intro_imp (.curry_rule (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))))

theorem stage_7 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_8 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      (imp (atom 17) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_9 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 17)]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_10 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 17)]
      (imp (atom 17) bot) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_11 :
    valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 17),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  (.both (.both (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))) (.intro_imp (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))) (.both (.intro_imp (.both
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))))))

theorem stage_12 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_13 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot)]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot)]
      (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9))) (conj
      (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_15 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23)))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_16 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23)))]
      (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9))) (conj
      (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_17 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot)]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_18 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot)]
      (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9))) (conj
      (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_19 :
    valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (disj (atom 10) (imp (atom 10) bot))]
      (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9))) (conj
      (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) :=
  (.both (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _)))))))) (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use
    (.tail _ (.tail _ (.head _))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.absurd (.head _)))) (.use (.head _))))))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head
    _)))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head _))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.absurd (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd
    (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.absurd (.head _))))))))
    (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))))
    (.absurd (.head _))))))))))))

theorem stage_20 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (disj (atom 9) (imp (atom 9) bot)),
       (disj (atom 15) (imp (atom 15) bot)),
       (disj (atom 16) (imp (atom 16) bot)),
       (disj (atom 17) (imp (atom 17) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9))) (conj
      (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_21 :
    valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (imp (imp (imp (atom 10) bot) bot) (atom 10))]
      (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9))) (conj
      (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) :=
  (.both (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _))))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use
    (.head _)))))))) (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.use (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head
    _))))) (.use (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.nested (.tail _ (.tail _ (.head _)))
    (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd
    (.head _)))) (.use (.head _)))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.absurd (.head _)))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.absurd (.head _))))
    (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _)))))))) (.nested (.head _) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.head _) (.absurd (.head _)))) (.use (.head _))))) (.use (.head _))))))))))

theorem stage_22 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (imp (imp (imp (atom 9) bot) bot) (atom 9)),
       (imp (imp (imp (atom 15) bot) bot) (atom 15)),
       (imp (imp (imp (atom 16) bot) bot) (atom 16)),
       (imp (imp (imp (atom 17) bot) bot) (atom 17)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9))) (conj
      (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_23 :
    valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot)]
      (imp (imp (conj (conj (imp (atom 9) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 9)))
      (conj (imp (atom 10) (imp (atom 16) bot)) (imp (imp (atom 16) bot) (atom 10)))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.absurd (.head _)))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _))))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.absurd (.head _))))
    (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))) (.head _) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.use (.head _)))))) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.absurd (.head _))))))) (.use (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.absurd (.head _)))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested (.tail _
    (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.use (.head _))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.use
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.nested (.tail _ (.tail _ (.head
    _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.curry_rule (.head _) (.nested (.head _) (.intro_imp (.intro_imp (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.nested (.head _) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.use (.head
    _)))))) (.nested (.head _) (.intro_imp (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.absurd (.head _)))) (.absurd (.head _))))))) (.absurd (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.nested
    (.tail _ (.tail _ (.head _))) (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))) (.absurd (.head _)))) (.use (.head _))))))))))))))))

theorem stage_24 :
    valid
      [(imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 24),
       (atom 17),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  (.both (.both (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head
    _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))
    (.both (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _)))))))))) (.intro_imp (.step (.tail _ (.head _)) (.tail _ (.tail _
    (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.head _)))
    (.head _) (.use (.head _))))))))))))

theorem stage_25 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(atom 24),
       (atom 17),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_27 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot) (imp (atom 17) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    valid
      [(imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (atom 17) (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_29 :
    ¬valid
      [(imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 24),
       (atom 17),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(atom 17),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot) (imp (atom 17) bot))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_32 :
    valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (atom 17) (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem stage_33 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 17),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_35 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (atom 24)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_36 :
    ¬valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 17)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23))),
       (imp (conj (imp (atom 15) (atom 16)) (imp (atom 16) (atom 15))) bot),
       (conj (imp (atom 23) (imp (atom 15) bot)) (imp (imp (atom 15) bot) (atom 23))),
       (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot)]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(atom 24),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 17),
       (conj (imp (atom 23) (atom 9)) (imp (atom 9) (atom 23)))]
      (conj (conj (imp (atom 9) (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23))) (atom 9))) (conj (imp (atom 10)
      (conj (imp (atom 23) (atom 24)) (imp (atom 24) (atom 23)))) (imp (conj (imp (atom 23) (atom
      24)) (imp (atom 24) (atom 23))) (atom 10)))) :=
  (.both (.both (.intro_imp (.both (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.intro_imp
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))))) (.intro_imp (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail
    _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _)))))))) (.both (.intro_imp (.both
    (.intro_imp (.use (.tail _ (.tail _ (.head _))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _
    (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use (.head
    _))))))))))))

theorem menu_2 :
    valid
      [(imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (conj (atom 17) (imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _)))))

theorem menu_3 :
    valid
      [(imp (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9))) bot),
       (imp (atom 17) (conj (imp (atom 9) (atom 10)) (imp (atom 10) (atom 9)))),
       (atom 17)]
      bot :=
  (.curry_rule (.head _) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.use (.head _)))))))

end Tests.Persistence.OpenQuestion
