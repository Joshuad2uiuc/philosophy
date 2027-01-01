module

import Philosophy.Logic.Studies.Graphs

namespace StudyGraphsTests
open Philosophy.Logic.Studies.Graphs
open Graph

/- Two cuts, but with other inscriptions between them. The first atom
can be erased under the second cut without cancelling either boundary. -/
example : Derives
    (cut (beside (atom 3) (cut (beside (atom 0) (atom 1)))))
    (cut (beside (atom 3) (cut (atom 1)))) :=
  (erasure_and_insertion (atom 0) (atom 1)
    (.inside (.right (atom 3) (.inside .here)))).1 rfl

example : ¬ Derives (cut (beside (atom 0) (atom 1))) (cut (atom 1)) :=
  odd_boundary.2

/- Start on the blank sheet and discharge a hypothetical inscription. -/
example : Derives blank (conditional (atom 2) (atom 2)) :=
  (conditional_rule ..).mpr (.trans (.exchange _ _) (.erase _ _))

/- Chain two conditionals and use the result beside its antecedent. -/
example : Entails
    (beside (atom 0)
      (beside (conditional (atom 0) (atom 1)) (conditional (atom 1) (atom 2))))
    (atom 2) :=
  ((conditional_rule ..).mp (chain _ _ _)).sound

/- A matching token in another cut cannot authorize deiteration. -/
example : ¬ Derives (beside (cut (atom 0)) (cut (beside (atom 0) (atom 1))))
    (beside (cut (atom 0)) (cut (atom 1))) :=
  sibling_boundary.2

end StudyGraphsTests
