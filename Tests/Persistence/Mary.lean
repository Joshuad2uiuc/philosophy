module

import Philosophy.Logic.Persistence

/-!
# Synthetic persistence tests · Mary (020)

The actual option always remains and the target about others is true there. The only rival options
all reverse it. They involve an error about the public lesson, a joint quality swap, or an
others-only swap. The latter two keep the public lesson and the physical dossier fixed.

 0  a  joint quality swap left open
 1  b  others-only swap left open
 3  d  genuine physical duplicate reverses target
10  k  target settled before release
11  l  error about public lesson left open
13  n  target settled after experience
17  r  shared response assumed
18  s  Mary can distinguish joint swap by seeing red
19  t  first-person identification fixed in advance
20  u  public lesson fixed in advance
-/

namespace Tests.Persistence.Mary

open Philosophy.Logic.Persistence
open Form

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/- Constructive consequences and countermodels · 44 -/

theorem stage_1 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_2 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_3 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_4 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_5 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem stage_6 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0)]
      (conj (conj (imp (atom 10) bot) (atom 13)) (atom 3)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_7 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (atom 3) bot)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem stage_8 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (atom 3) bot)]
      (conj (conj (imp (atom 10) bot) (atom 13)) (atom 3)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_9 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (atom 3) bot)]
      (conj (conj (imp (atom 10) bot) (atom 13)) (imp (atom 3) bot)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))))) (.use (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))

theorem stage_10 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem stage_11 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      (conj (conj (imp (atom 10) bot) (atom 13)) (imp (atom 3) bot)) :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_12 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      (conj (conj (imp (atom 10) bot) (atom 13)) (atom 3)) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))))))))))))))) (.use (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))) (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _)
    (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _))))))) (.two_rules (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (.use (.head _)))))

theorem stage_13 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_14 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      (conj (conj (imp (atom 10) bot) (atom 13)) (atom 3)) :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_15 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      (conj (conj (imp (atom 10) bot) (atom 3)) (conj (imp (atom 13) (imp (atom 1) bot)) (imp (imp
      (atom 1) bot) (atom 13)))) :=
  (.both (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _)))))))) (.two_rules (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (.step (.head _) (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))) (.use (.head _))))) (.both (.intro_imp (.intro_imp (.unpack (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.head _) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _)))))) (.use (.head _)))))))) (.intro_imp (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.unpack (.tail _ (.tail
    _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail
    _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use
    (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.head _) (.use (.head _))))) (.use (.head _))))))))

theorem stage_16 :
    valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.step
    (.head _) (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _))))))))))))))))) (.use (.head _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _
    (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (.nested
    (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp (.cases_on_or (.head _) (.cases_on_or
    (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))) (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head _))))) (.step (.tail _ (.tail _
    (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem stage_17 :
    ¬valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13)))]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_18 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_19 :
    ¬valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (conj (conj (conj (imp (atom 10) bot) (atom 13)) (imp (atom 3) bot)) (atom 20))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_20 :
    valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (conj (atom 1) (atom 13))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_21 :
    ¬valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_22 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (imp (atom 17) (imp (atom 1) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack
    (.tail _ (.tail _ (.head _))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
    _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))) (.nested (.tail _ (.tail _ (.head _))) (.intro_imp (.cases_on_or (.head _)
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head
    _)))))))

theorem stage_23 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13)))]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_24 :
    ¬valid
      [(imp (atom 17) (imp (atom 1) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_25 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (conj (conj (conj (imp (atom 10) bot) (atom 13)) (imp (atom 3) bot)) (atom 20))]
      bot :=
  counter [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_26 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (conj (atom 1) (atom 13))]
      bot :=
  (.unpack (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step
    (.tail _ (.tail _ (.head _))) (.tail _ (.head _)) (.two_rules (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem stage_27 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (imp (atom 17) (imp (atom 1) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_28 :
    valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head
    _)))))))) (.unpack (.head _) (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.tail _ (.head _)))))))))) (.nested (.tail _ (.tail _ (.tail _ (.head _)))) (.intro_imp
    (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _)))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.head
    _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _)))))
    (.step (.tail _ (.tail _ (.tail _ (.head _)))) (.head _) (.use (.head _))))) (.use (.head
    _)))))))

theorem stage_29 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_30 :
    ¬valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_31 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.head _)
    (.tail _ (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _
    (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use
    (.head _)))))))) (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.step (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.head _))))))))) (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.head _))))))) (.nested (.tail _ (.head _)) (.intro_imp (.cases_on_or (.head _)
    (.cases_on_or (.head _) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))) (.head _) (.use (.head _))) (.unpack (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (.use (.head
    _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) (.use
    (.head _))))) (.use (.head _)))))))

theorem stage_32 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13)))]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] rfl

theorem stage_33 :
    ¬valid
      [(atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_34 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (conj (conj (conj (imp (atom 10) bot) (atom 13)) (imp (atom 3) bot)) (atom 20))]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_35 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (conj (atom 1) (atom 13))]
      bot :=
  (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.unpack (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.step (.tail _ (.tail _ (.head _)))
    (.tail _ (.head _)) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail
    _ (.head _)))) (.use (.head _)))))))

theorem stage_36 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_37 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] rfl

theorem stage_38 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18)]
      bot :=
  counter [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

theorem stage_39 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_40 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_41 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_42 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (atom 3) bot)]
      bot :=
  counter [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_43 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      bot :=
  counter [7, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 7, 0, 7] rfl

theorem stage_44 :
    ¬valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (imp (atom 19) (imp (atom 0) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (imp (atom 19) bot),
       (atom 0),
       (imp (disj (atom 0) (atom 1)) (atom 3))]
      bot :=
  counter [7, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7] rfl

/- Assumption menu certificates · 3 -/

theorem menu_1 :
    valid
      [(imp (atom 20) (imp (atom 11) bot)),
       (imp (atom 17) (imp (atom 1) bot)),
       (conj (imp (atom 10) (imp (disj (disj (atom 11) (atom 0)) (atom 1)) bot)) (imp (imp (disj (disj
         (atom 11) (atom 0)) (atom 1)) bot) (atom 10))),
       (conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (atom 20),
       (atom 18),
       (atom 17),
       (atom 0)]
      (conj (imp (atom 10) bot) (atom 13)) :=
  (.both (.intro_imp (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.head _) (.tail _
    (.tail _ (.head _))) (.two_rules (.head _) (.two_rules (.head _) (.step (.tail _ (.head _))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (.use (.head _))))))))
    (.step (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.unpack (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.nested (.tail _ (.head
    _)) (.intro_imp (.cases_on_or (.head _) (.cases_on_or (.head _) (.step (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (.head _) (.use (.head _)))
    (.unpack (.head _) (.step (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.head _)))))))))))))))) (.use (.head _))))) (.step (.tail _ (.tail _ (.tail _ (.tail _ (.tail
    _ (.head _)))))) (.head _) (.use (.head _))))) (.use (.head _)))))))

theorem menu_2 :
    valid
      [(conj (imp (atom 13) (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1))
         bot)) (imp (imp (disj (disj (atom 11) (conj (atom 0) (imp (atom 18) bot))) (atom 1)) bot)
         (atom 13))),
       (conj (atom 1) (atom 13))]
      bot :=
  (.unpack (.head _) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step (.tail _ (.tail _
    (.head _))) (.tail _ (.head _)) (.two_rules (.head _) (.step (.tail _ (.head _)) (.tail _
    (.tail _ (.tail _ (.head _)))) (.use (.head _)))))))

theorem menu_3 :
    valid
      [(imp (atom 17) (imp (atom 1) bot)),
       (atom 17),
       (conj (atom 1) (atom 13))]
      bot :=
  (.step (.head _) (.tail _ (.head _)) (.unpack (.tail _ (.tail _ (.tail _ (.head _)))) (.step
    (.tail _ (.tail _ (.head _))) (.head _) (.use (.head _)))))

end Tests.Persistence.Mary
