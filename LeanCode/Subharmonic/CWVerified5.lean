import Subharmonic.CWCheck5
import Subharmonic.CWThreePointPoly

namespace Subharmonic
open CWThreePoint CWPolynomial

/-- The degree-5 energy of the orthogonal pentagons is minimal among all ten-site unit clouds. -/
theorem moment_5_certified {X : Cloud} (hu : UnitCloud X) :
    0 ≤ delta X (fun z => z^5) :=
  let he : eval CWRoot5.polynomial = CWRoot5.F :=
    funext fun u => funext fun v => funext fun w => CWRoot5.eval_polynomial u v w
  moment_of_check (he.symm ▸ CWRoot5.positive) (fun _ _ _ => CWLocal5.S_nonneg)
    CWCheck5.identical hu

#print axioms moment_5_certified
end Subharmonic
