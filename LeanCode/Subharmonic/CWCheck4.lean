import Subharmonic.CWThreePointPoly
import Subharmonic.CWRoot4
import Subharmonic.CWLocal4

namespace Subharmonic.CWCheck4
open CWPolynomial CWThreePoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem identical : check (targetPoly 4)
    (add (cyclicPoly CWRoot4.polynomial) (symPoly CWLocal4.S)) = true := by
  decide +kernel

end Subharmonic.CWCheck4
