module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Noncontradiction (043)

Two crossings A and B receive independent positive and negative support. A response can be go,
reject, or suspend by doing neither. The common-cue rule compares actions across crossings. No
truth table for negation is stipulated.

 0  a  go at A
 1  b  go at B
 2  c  crossings share a cue
12  m  negative support at B
13  n  negative support at A
15  p  positive support at A
16  q  positive support at B
23  x  reject A
24  y  reject B
-/

namespace Tests.Persistence.Noncontradiction

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 60 -/

theorem stage_1 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.use
    (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))

theorem stage_2 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_5 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_6 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot))]
      (imp (imp (atom 1) bot) (atom 24)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12))]
      (imp (imp (atom 1) bot) (atom 24)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_9 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_10 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 16) (imp (atom 16) bot))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _)
    (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.use (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.head _) (.absurd (.head _))))))))) (.unpack (.tail _ (.tail _
    (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)) (.step (.tail _
    (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.head _) (.absurd (.head _)))))) (.use (.head _))))))))

theorem stage_11 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12)),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 12) (imp (atom 12) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 15) (imp (atom 15) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12)),
       (disj (atom 0) (imp (atom 0) bot)),
       (disj (atom 1) (imp (atom 1) bot)),
       (disj (atom 2) (imp (atom 2) bot)),
       (disj (atom 13) (imp (atom 13) bot)),
       (disj (atom 15) (imp (atom 15) bot)),
       (disj (atom 16) (imp (atom 16) bot)),
       (disj (atom 23) (imp (atom 23) bot)),
       (disj (atom 24) (imp (atom 24) bot))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_13 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 16) bot) bot) (atom 16))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.curry_rule (.tail _ (.head
    _)) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))) (.use (.head _)) (.step (.tail _ (.head _)) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (.intro_imp (.step (.tail
    _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.head _) (.use (.head _))))) (.use (.head _)))))))
    (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.head
    _)))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _ (.head _)) (.head _)
    (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.intro_imp
    (.step (.tail _ (.tail _ (.head _))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))))) (.use (.head _))))
    (.use (.head _))))))))

theorem stage_14 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12)),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 12) bot) bot) (atom 12)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 15) bot) bot) (atom 15)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_15 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12)),
       (imp (imp (imp (atom 0) bot) bot) (atom 0)),
       (imp (imp (imp (atom 1) bot) bot) (atom 1)),
       (imp (imp (imp (atom 2) bot) bot) (atom 2)),
       (imp (imp (imp (atom 13) bot) bot) (atom 13)),
       (imp (imp (imp (atom 15) bot) bot) (atom 15)),
       (imp (imp (imp (atom 16) bot) bot) (atom 16)),
       (imp (imp (imp (atom 23) bot) bot) (atom 23)),
       (imp (imp (imp (atom 24) bot) bot) (atom 24))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_16 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12))]
      (imp (imp (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) bot) bot) :=
  (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.cases_on_or (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.both (.use
    (.tail _ (.tail _ (.tail _ (.head _))))) (.curry_rule (.tail _ (.head _)) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _)))))))) (.use
    (.head _)))) (.step (.tail _ (.head _)) (.head _) (.nested (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.intro_imp (.both
    (.curry_rule (.tail _ (.head _)) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _)) (.step
    (.tail _ (.head _)) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (.head
    _) (.use (.head _))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.absurd (.head _)))))
    (.use (.tail _ (.tail _ (.tail _ (.head _))))))) (.use (.head _)))))))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (imp (imp (atom 24) bot) (conj (atom 16) (atom 12))) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (imp (atom 2) (imp (conj (conj (atom 15) (imp (atom 13) bot)) (conj (atom 12) (imp (atom 16)
      bot))) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head _))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _
    (.tail _ (.head _))) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head
    _)))))))))))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_21 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (imp (atom 2) (imp (conj (conj (atom 15) (imp (atom 13) bot)) (conj (atom 12) (imp (atom 16)
      bot))) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.use (.head _))))))))))))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (imp (atom 2) (imp (conj (atom 15) (atom 12)) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_23 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head
    _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _)
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _)))))))))))))

theorem stage_24 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (imp (atom 2) (imp (conj (atom 15) (atom 12)) bot)) :=
  (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.tail _
    (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head
    _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.cases_on_or (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.use
    (.head _))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.use (.head _)))))))) (.step (.tail _ (.tail _ (.head _))) (.head _) (.use
    (.head _)))))))))))))))))))))

theorem stage_25 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 15) (imp (atom 13) bot))) (imp (conj (atom 15) (imp (atom
         13) bot)) (atom 0))) (conj (imp (atom 1) (conj (atom 16) (imp (atom 12) bot))) (imp (conj
         (atom 16) (imp (atom 12) bot)) (atom 1)))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_26 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 15) (imp (atom 13) bot))) (imp (conj (atom 15) (imp (atom
         13) bot)) (atom 0))) (conj (imp (atom 1) (conj (atom 16) (imp (atom 12) bot))) (imp (conj
         (atom 16) (imp (atom 12) bot)) (atom 1)))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (imp (atom 2) (imp (conj (atom 15) (atom 12)) bot)) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_27 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 15) (imp (atom 13) bot))) (imp (conj (atom 15) (imp (atom
         13) bot)) (atom 0))) (conj (imp (atom 1) (conj (atom 16) (imp (atom 12) bot))) (imp (conj
         (atom 16) (imp (atom 12) bot)) (atom 1)))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      (imp (conj (atom 2) (conj (atom 15) (imp (atom 13) bot))) (conj (atom 16) (imp (atom 12)
      bot))) :=
  (.intro_imp (.both (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.head _)))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack (.head _) (.use (.head
    _))))))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.head _) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.curry_rule (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head
    _)))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.unpack
    (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (.use (.head
    _)))))))))))))))))))

theorem stage_28 :
    valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1)))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.head _)) (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.head _)))) (.use
    (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.head _))) (.step (.tail _ (.head _)) (.head _) (.step (.head _)
    (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))))))))

theorem stage_29 :
    ¬valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1)))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_31 :
    ¬valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 15) (atom 13)) (imp (atom 0) bot)) (atom 16)) (imp (atom
         12) bot)) (atom 1)) (imp (atom 2) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_32 :
    valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_33 :
    ¬valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_34 :
    valid
      [(conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _
    (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _)))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))))

theorem stage_35 :
    ¬valid
      [(conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_37 :
    ¬valid
      [(conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 15) (atom 13)) (imp (atom 0) bot)) (atom 16)) (imp (atom
         12) bot)) (atom 1)) (imp (atom 2) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_38 :
    valid
      [(conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.curry_rule (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))) (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.head _)) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))))))))) (.head _) (.use (.head _)))))))))))))))))

theorem stage_39 :
    ¬valid
      [(conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_40 :
    valid
      [(imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step
    (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head
    _)))))))))))) (.intro_imp (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.use (.head _)))))))))))))

theorem stage_41 :
    ¬valid
      [(imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_42 :
    valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))))

theorem stage_43 :
    ¬valid
      [(imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 15) (atom 13)) (imp (atom 0) bot)) (atom 16)) (imp (atom
         12) bot)) (atom 1)) (imp (atom 2) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_44 :
    valid
      [(imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _) (.unpack
    (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.unpack
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem stage_45 :
    ¬valid
      [(imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_46 :
    ¬valid
      []
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 15) (atom 13)) (imp (atom 0) bot)) (atom 16)) (imp (atom
         12) bot)) (atom 1)) (imp (atom 2) bot))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 7, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_48 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_49 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_50 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 15) (atom 13)) (imp (atom 0) bot)) (atom 16)) (imp (atom
         12) bot)) (atom 1)) (imp (atom 2) bot))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))))))))))

theorem stage_51 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.curry_rule
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.head _)) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.head _)) (.unpack (.tail _ (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.tail _
    (.head _)) (.unpack (.tail _ (.head _)) (.unpack (.head _) (.unpack (.head _) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))))))))))) (.head _) (.unpack (.head _) (.unpack (.tail _ (.head
    _)) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head _))))))))))))))))))

theorem stage_52 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_53 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23)))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_54 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_55 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_56 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (atom 0) (imp (atom 1) bot)),
       (disj (atom 16) (atom 12))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_57 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_58 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (conj (atom 15) (imp (atom 13) bot)) (atom 0)) (imp (conj (atom 16) (imp (atom 12)
         bot)) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_59 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_60 :
    ¬valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (conj (imp (atom 0) (conj (atom 15) (imp (atom 13) bot))) (imp (conj (atom 15) (imp (atom
         13) bot)) (atom 0))) (conj (imp (atom 1) (conj (atom 16) (imp (atom 12) bot))) (imp (conj
         (atom 16) (imp (atom 12) bot)) (atom 1)))),
       (conj (imp (conj (atom 13) (imp (atom 15) bot)) (atom 23)) (imp (conj (atom 12) (imp (atom 16)
         bot)) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (disj (atom 16) (atom 12))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] rfl

/- Assumption menu certificates · 9 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _
    (.tail _ (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))) (.intro_imp
    (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.curry_rule (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem menu_3 :
    valid
      [(imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem menu_4 :
    valid
      [(conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24))),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head
    _))))))))))))

theorem menu_5 :
    valid
      [(imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot)))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head
    _))))))))))))

theorem menu_6 :
    valid
      [(conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (conj (atom 15) (atom 13)) (conj (imp (atom 0) bot) (imp (atom 23) bot))) (imp (conj
         (atom 16) (atom 12)) (conj (imp (atom 1) bot) (imp (atom 24) bot))))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _
    (.head _)))) (.step (.head _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))))))) (.intro_imp (.unpack (.tail _
    (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.head _) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head
    _) (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.use (.head _)))))))))))))

theorem menu_7 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (conj (imp (atom 15) (atom 0)) (imp (atom 16) (atom 1))),
       (conj (imp (atom 13) (atom 23)) (imp (atom 12) (atom 24)))]
      (conj (imp (conj (atom 15) (atom 13)) bot) (imp (conj (atom 16) (atom 12)) bot)) :=
  (.both (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _)) (.step (.tail
    _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.step (.head _) (.tail _ (.head _)) (.use
    (.head _)))))))))))) (.intro_imp (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _))))))) (.curry_rule (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.head _)) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail
    _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.head _))
    (.step (.head _) (.tail _ (.head _)) (.use (.head _)))))))))))))

theorem menu_8 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (imp (atom 2) (conj (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0))) (conj (imp (atom 23)
         (atom 24)) (imp (atom 24) (atom 23))))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))))))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))))))))))))))) (.head _) (.use (.head _)))))))))))))

theorem menu_9 :
    valid
      [(conj (imp (conj (atom 0) (atom 23)) bot) (imp (conj (atom 1) (atom 24)) bot)),
       (imp (atom 2) (conj (imp (atom 0) (atom 1)) (imp (atom 1) (atom 0)))),
       (conj (conj (conj (conj (conj (conj (atom 2) (atom 15)) (imp (atom 13) bot)) (imp (atom 16) bot))
         (atom 12)) (atom 0)) (imp (atom 1) bot))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.head _) (.unpack (.head _) (.unpack (.head _)
    (.unpack (.head _) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.head _) (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.head _) (.use (.head
    _))))))))))))

end Tests.Persistence.Noncontradiction
