module

import Philosophy.Arguments.Cogito.All

namespace Philosophy.Tests.Cogito
open Philosophy.Arguments.Cogito
open Inquiry Reasoning Network

-- A report of doubt can concern a different person.
example : ¬ (aDoubt supports here) := refute shift

-- A first-person attribution changes what the report establishes.
example (a : Episode) (d : aDoubt a) (own : mine a) :
    Fixes (learn aDoubt mine) a here :=
  (information_bridge aDoubt mine here a).mpr ⟨⟨d, own⟩, cogito⟩

-- Cross-check the class of acts used by two routes.
example (k : Cartesian.ClassOfActs) (fit : Reason.Fits k)
    (avow : Reason.Transfers k .avow)
    (link : context k alongside sensation supports sustained) :
    ∀ m, k m ↔ Cartesian.Mental m :=
  (joint_scope k fit).mp ⟨avow, link⟩

end Philosophy.Tests.Cogito
