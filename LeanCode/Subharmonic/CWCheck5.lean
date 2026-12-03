import Subharmonic.CWThreePointPoly
import Subharmonic.CWRoot5
import Subharmonic.CWLocal5

namespace Subharmonic.CWCheck5
open CWPolynomial CWThreePoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem identical : check (targetPoly 5)
    (add (cyclicPoly CWRoot5.polynomial) (symPoly CWLocal5.S)) = true := by
  decide +kernel

end Subharmonic.CWCheck5
