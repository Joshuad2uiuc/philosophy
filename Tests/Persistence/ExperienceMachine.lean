module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · ExperienceMachine (084)

One chooser compares real authorship, receipt of another’s real book and simulated authorship with
matched felt histories. Continuity means genuine causal links to earlier memories. Either only the
author has it or all three share it. Only strict pairwise advantages from listed sources count,
without offsetting costs.

 0  a  values personal authorship
 1  b  values a real book
 2  c  only the real author has continuous memories
 5  f  wording favors authors over recipients
12  m  values continuity
15  p  author beats simulation
16  q  recipient beats simulation
17  r  author beats recipient
-/

namespace Tests.Persistence.ExperienceMachine

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 47 -/

theorem stage_1 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_2 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_3 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (imp (atom 16) bot)]
      (atom 0) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (imp (atom 16) bot),
       (atom 2)]
      (atom 0) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_5 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (imp (atom 16) bot),
       (atom 2)]
      (disj (atom 0) (atom 12)) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.take_left (.use (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.head _) (.absurd (.head _))))) (.unpack (.head _) (.take_right (.use (.head
    _))))))))

theorem stage_6 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (atom 2)]
      (atom 0) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_7 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (atom 2)]
      (disj (atom 0) (atom 12)) :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_8 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (atom 2),
       (atom 17)]
      (atom 0) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (atom 2),
       (atom 17)]
      (disj (atom 0) (atom 12)) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.cases_on_or (.head _) (.cases_on_or
    (.head _) (.take_left (.use (.head _))) (.unpack (.head _) (.take_right (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))) (.head _) (.absurd (.head _))))))

theorem stage_10 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (atom 2),
       (atom 17)]
      (atom 0) :=
  counter [0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 7] rfl

theorem stage_11 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (atom 2),
       (atom 17)]
      (disj (atom 0) (atom 12)) :=
  counter [0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_12 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 2) bot),
       (atom 17)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_13 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 2) bot),
       (atom 17)]
      (disj (atom 0) (atom 12)) :=
  counter [0, 7, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7] rfl

theorem stage_14 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 2) bot),
       (atom 17),
       (imp (atom 5) bot)]
      (atom 0) :=
  (.unpack (.tail _ (.tail _ (.head _))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.cases_on_or (.head _) (.cases_on_or (.head _)
    (.use (.head _)) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.tail _ (.head _))
    (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.head _) (.absurd (.head _))))))

theorem stage_15 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (atom 15),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _
    (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))) (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.absurd (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.tail _ (.head _)) (.absurd (.head _))))))))

theorem stage_16 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (atom 15),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_18 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (conj (atom 15) (atom 16)) (conj (imp (atom 0) bot) (imp (atom 17) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_19 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (conj (atom 17) (imp (atom 0) bot)) (conj (imp (atom 2) bot) (imp (atom 5) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.cases_on_or (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))

theorem stage_20 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (atom 15),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_21 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))) (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (.head _) (.absurd (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))) (.tail _ (.head _)) (.absurd (.head _))))))))

theorem stage_22 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15)]
      (atom 0) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] rfl

theorem stage_23 :
    ¬valid
      [(conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (conj (conj (atom 15) (atom 16)) (conj (imp (atom 0) bot) (imp (atom 17) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_25 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (conj (conj (atom 17) (imp (atom 0) bot)) (conj (imp (atom 2) bot) (imp (atom 5) bot)))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.cases_on_or (.head _)
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))

theorem stage_26 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_27 :
    valid
      [(conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (imp (atom 5) bot),
       (imp (atom 2) bot),
       (atom 17)]
      (atom 0) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))

theorem stage_28 :
    ¬valid
      [(conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_29 :
    ¬valid
      [(imp (atom 5) bot),
       (imp (atom 2) bot),
       (atom 17)]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (conj (atom 15) (atom 16)) (conj (imp (atom 0) bot) (imp (atom 17) bot)))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_31 :
    valid
      [(conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (conj (atom 17) (imp (atom 0) bot)) (conj (imp (atom 2) bot) (imp (atom 5) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.cases_on_or (.head _) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _)))))))))

theorem stage_32 :
    ¬valid
      [(conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (imp (atom 5) bot),
       (imp (atom 2) bot),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_33 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.head _)
    (.absurd (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.head _)) (.absurd (.head _))))))))

theorem stage_34 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17)))]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_35 :
    ¬valid
      [(atom 15),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      (atom 0) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0] rfl

theorem stage_36 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (conj (atom 15) (atom 16)) (conj (imp (atom 0) bot) (imp (atom 17) bot)))]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_37 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (conj (atom 17) (imp (atom 0) bot)) (conj (imp (atom 2) bot) (imp (atom 5) bot)))]
      bot :=
  (.unpack (.tail _ (.tail _ (.head _))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.head _))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _) (.cases_on_or
    (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.tail _ (.head _)) (.use (.head _))))) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use (.head _)))))))))

theorem stage_38 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_40 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_41 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (imp (atom 16) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (imp (atom 16) bot),
       (atom 2)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (atom 2)]
      bot :=
  counter [0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0] rfl

theorem stage_44 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 5) bot),
       (atom 2),
       (atom 17)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_45 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (atom 2),
       (atom 17)]
      bot :=
  counter [7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_46 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 2) bot),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_47 :
    ¬valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (atom 15),
       (imp (atom 2) bot),
       (atom 17),
       (imp (atom 5) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (imp (atom 5) bot),
       (imp (atom 2) bot),
       (atom 17)]
      (atom 0) :=
  (.unpack (.head _) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.unpack (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))) (.tail _ (.head _)) (.absurd (.head _))))) (.step (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.head _) (.absurd (.head _))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 17) (disj (disj (atom 0) (conj (atom 12) (atom 2))) (atom 5))) (imp (disj (disj
         (atom 0) (conj (atom 12) (atom 2))) (atom 5)) (atom 17))),
       (conj (conj (atom 17) (imp (atom 0) bot)) (conj (imp (atom 2) bot) (imp (atom 5) bot)))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (.tail _ (.head _))
    (.unpack (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.head _) (.cases_on_or (.head _) (.cases_on_or (.head _) (.step
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _) (.use (.head _))) (.unpack (.head
    _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.head _)) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _)))))))))

theorem menu_3 :
    valid
      [(conj (imp (atom 15) (disj (disj (atom 0) (atom 1)) (conj (atom 12) (atom 2)))) (imp (disj (disj
         (atom 0) (atom 1)) (conj (atom 12) (atom 2))) (atom 15))),
       (conj (imp (atom 16) (atom 1)) (imp (atom 1) (atom 16))),
       (atom 15),
       (imp (atom 16) bot),
       (imp (atom 2) bot)]
      (atom 0) :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.use (.head _)) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))) (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.head _) (.absurd
    (.head _))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (.tail _ (.head
    _)) (.absurd (.head _))))))))

end Tests.Persistence.ExperienceMachine
