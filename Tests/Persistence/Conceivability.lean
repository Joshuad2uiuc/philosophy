module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Conceivability (047)

Two descriptions pick eligible candidates at tied top rank unless the scope of comparison changes.
A third unreal inferior is stipulated to improve to the first. The shared-source rule tests a
separate argument in Monologion IV.

 0  a  first is actual
 1  b  second is actual
 3  d  a non-ranking relation distinguishes them
 8  i  the descriptions pick one bearer
13  n  the candidates share one nature
18  s  their excellence depends on an eligible external source
23  x  first has a superior conceivable eligible rival
24  y  second has a superior conceivable eligible rival
-/

namespace Tests.Persistence.Conceivability

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 172 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_2 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.use (.head _))
    (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.use (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head
    _))))))))

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.intro_imp (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.use (.head _))))) (.use (.head _))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_9 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (conj (conj (atom 0) (atom 1)) (atom 8)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_11 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use
    (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack (.tail _ (.tail _
    (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _)) (.step (.tail _ (.tail _ (.head
    _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.absurd (.head _))))))))

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.use (.head _))))))

theorem stage_15 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot)]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot)]
      (conj (conj (atom 0) (atom 1)) (atom 8)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _))))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.use (.head _))))))

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_25 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_27 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13))]
      (conj (conj (atom 0) (atom 1)) (atom 8)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))))

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))) (.use (.head _))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (conj (atom 0) (atom 1)) (atom 8)) :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_38 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))))))) (.unpack (.head
    _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.absurd (.head _))))) (.use (.head _)))))

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_41 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.absurd (.head _)))))
    (.use (.head _)))))

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (imp (imp (conj (conj (atom 0) (atom 1)) (atom 13)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))))

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_48 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_49 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))) (.use (.head _))))))

theorem stage_50 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_51 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_52 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_53 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (.use (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))))))) (.unpack (.head
    _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.absurd (.head _))))) (.use (.head _)))))

theorem stage_55 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [7, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_57 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.absurd (.head _)))))
    (.use (.head _)))))

theorem stage_58 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [7, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_60 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (imp (imp (conj (conj (atom 0) (atom 1)) (atom 13)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _ (.head _)) (.use (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.use
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))))))))

theorem stage_61 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_62 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (conj (atom 0) (atom 1)) (atom 13)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_63 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_64 :
    valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.cases_on_or
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.take_left (.use (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _))))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.take_right (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.head _))))
    (.head _) (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _)))))))
    (.cases_on_or (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.absurd (.head _))))) (.use (.head _))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.tail _ (.head _)) (.absurd (.head _))))) (.use (.head _)))))

theorem stage_65 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_66 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_67 :
    valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.tail _ (.head _)) (.cases_on_or (.tail _ (.tail _ (.head _))) (.take_left
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head _))))
    (.take_right (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _))))) (.use (.head _)))))) (.cases_on_or (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.head _) (.absurd (.head _))))) (.use (.head _))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.absurd (.head _))))) (.use
    (.head _)))))

theorem stage_68 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_69 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_70 :
    valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (imp (imp (conj (disj (atom 0) (atom 1)) (atom 13)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.curry_rule (.tail _ (.tail _ (.head _)))
    (.two_rules (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head _) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.use (.head
    _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.use (.head _))))))))))

theorem stage_71 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_72 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0] rfl

theorem stage_73 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_74 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))))

theorem stage_75 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_76 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_77 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))
    (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))) (.use (.head _))))))

theorem stage_78 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_79 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_80 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_81 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_82 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.take_left (.use (.head _))) (.step (.tail _ (.head _)) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head
    _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.absurd (.head _))))) (.use (.head _)))))

theorem stage_83 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.take_right (.use (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head
    _))))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.absurd (.head _))))) (.use (.head _)))))

theorem stage_84 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_85 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head
    _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.absurd (.head _))))) (.use (.head _)))))

theorem stage_86 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use
    (.head _))))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))) (.use (.head _)))))

theorem stage_87 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_88 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (imp (imp (conj (disj (atom 0) (atom 1)) (atom 13)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head
    _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _)
    (.use (.head _))))))))))

theorem stage_89 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_90 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack (.tail _ (.tail
    _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)) (.step (.tail _
    (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _))))))))

theorem stage_91 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_92 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_93 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.use (.head _))))))

theorem stage_94 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_95 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_96 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_97 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_98 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.take_left (.use (.head _))) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))) (.use
    (.head _)))))

theorem stage_99 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.take_right (.use (.head _))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))) (.unpack
    (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _)
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head
    _))))) (.use (.head _)))))

theorem stage_100 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_101 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.take_left (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))))
    (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head
    _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd
    (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head
    _))))) (.use (.head _)))))

theorem stage_102 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.take_right (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _)))))
    (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.absurd (.head _))))) (.use (.head _)))))

theorem stage_103 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (disj (atom 0) (atom 1)) (atom 13)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_104 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (imp (imp (conj (disj (atom 0) (atom 1)) (atom 13)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.two_rules (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _)
    (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.head
    _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))))))))))

theorem stage_105 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot))) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_106 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot))) :=
  (.both (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.head _)
    (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.use
    (.head _)) (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _)))))))) (.unpack (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.absurd (.head _))))) (.use
    (.head _))))) (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.unpack (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.use (.head _))))))))))

theorem stage_107 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot))) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_108 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot))) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_109 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot))) :=
  (.both (.both (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head
    _))))) (.use (.head _)))))) (.unpack (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.head
    _)))) (.head _) (.absurd (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.absurd (.head _))))) (.use (.head _))))) (.intro_imp (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _))))))))))

theorem stage_110 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot))) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_111 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot))) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_112 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (imp (imp (conj (conj (conj (atom 0) (atom 1)) (atom 13)) (imp (atom 3) (imp (atom 8) bot)))
      bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.head _)
    (.curry_rule (.head _) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head
    _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.head _) (.use (.head _))))) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested
    (.head _) (.intro_imp (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (.head _) (.unpack
    (.head _) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.use (.head _))))))))) (.use (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.use (.head _)))))))))))

theorem stage_113 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_114 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.absurd (.head _))))))))

theorem stage_115 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_116 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_117 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.use
    (.head _))))))

theorem stage_118 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_119 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_120 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))

theorem stage_121 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_122 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_123 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (conj (conj (conj (conj (atom 0) (atom 1)) (imp (atom 23) bot)) (imp (atom 24) bot))
         (atom 3)) (imp (atom 8) bot)) (atom 13))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_124 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))))))

theorem stage_125 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_126 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_127 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head _))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.absurd (.head _))))))))

theorem stage_128 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_129 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_130 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head _))))) (.unpack
    (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.use
    (.head _))))))

theorem stage_131 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_132 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_133 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))

theorem stage_134 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_135 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (conj (conj (conj (conj (conj (atom 0) (atom 1)) (imp (atom 23) bot)) (imp (atom 24) bot))
         (atom 3)) (imp (atom 8) bot)) (atom 13))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_136 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))

theorem stage_137 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_138 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_139 :
    valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.use (.head _)) (.step (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))) (.head _) (.absurd (.head _))))))) (.unpack (.tail _ (.head _)) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.cases_on_or (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.use (.head _)) (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.absurd (.head _))))))))

theorem stage_140 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_141 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_142 :
    valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.intro_imp (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.nested (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.use (.head _))))))

theorem stage_143 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_144 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_145 :
    valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24)))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.nested (.tail _ (.tail _ (.tail _ (.head
    _)))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _))))))))

theorem stage_146 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_147 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_148 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (conj (conj (conj (conj (atom 0) (atom 1)) (imp (atom 23) bot)) (imp (atom 24) bot))
         (atom 3)) (imp (atom 8) bot)) (atom 13))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_149 :
    valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))))))

theorem stage_150 :
    ¬valid
      [(imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_151 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_152 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.use (.head _)) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _))))))) (.unpack (.head _) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.cases_on_or (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.use (.head
    _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail
    _ (.tail _ (.head _)))) (.head _) (.absurd (.head _))))))))

theorem stage_153 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_154 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 3) (imp (atom 3) bot)),
       (disj (atom 8) (imp (atom 8) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 18) (imp (atom 18) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_155 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1))]
      (conj (atom 0) (atom 1)) :=
  (.both (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head
    _))))) (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.intro_imp (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))) (.use (.head _))))))

theorem stage_156 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_157 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 3) bot) bot) (atom 3)),
       (imp (imp (imp (atom 8) bot) bot) (atom 8)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 18) bot) bot) (atom 18)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_158 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (imp (imp (conj (atom 0) (atom 1)) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.intro_imp (.nested (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.intro_imp (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
    (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))))))

theorem stage_159 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_160 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot))]
      (conj (atom 0) (atom 1)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_161 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (conj (conj (conj (conj (atom 0) (atom 1)) (imp (atom 23) bot)) (imp (atom 24) bot))
         (atom 3)) (imp (atom 8) bot)) (atom 13))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_162 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.unpack (.head _) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use
    (.head _)))))))

theorem stage_163 :
    ¬valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (imp (atom 23) bot) (imp (atom 24) bot))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_164 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_165 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_166 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_167 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_168 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_169 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_170 :
    ¬valid
      [(disj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_171 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_172 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      bot :=
  counter [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 40 -/

theorem menu_1 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_2 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_3 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))))))

theorem menu_4 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (conj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.use (.head _)))))))

theorem menu_5 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_6 :
    valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))

theorem menu_7 :
    valid
      [(conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 18) (disj (atom 23) (atom 24))),
       (conj (conj (atom 18) (imp (atom 23) bot)) (imp (atom 24) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))

theorem menu_8 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (disj (atom 18) (atom 13))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_9 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_10 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_11 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 3) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_12 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 3) bot),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_13 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 3) bot),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_14 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_15 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_16 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_17 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (atom 3)]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_18 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (atom 3),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_19 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (atom 3),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_20 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (atom 3),
       (disj (atom 18) (atom 13))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_21 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_22 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_23 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot)))))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_24 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_25 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_26 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_27 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_28 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_29 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot)]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_30 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_31 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_32 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_33 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_34 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (imp (atom 3) bot),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_35 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3)]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_36 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_37 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_38 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_39 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (conj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem menu_40 :
    ¬valid
      [(conj (imp (atom 23) bot) (imp (atom 24) bot)),
       (conj (imp (imp (atom 0) bot) (atom 23)) (imp (imp (atom 1) bot) (atom 24))),
       (imp (atom 8) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (conj (imp (atom
         23) (atom 24)) (imp (atom 24) (atom 23))) (conj (atom 13) (imp (atom 3) bot))))),
       (atom 3),
       (disj (atom 18) (atom 13)),
       (imp (atom 18) (disj (atom 23) (atom 24)))]
      (conj (atom 0) (atom 1)) :=
  counter [6, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

end Tests.Persistence.Conceivability
