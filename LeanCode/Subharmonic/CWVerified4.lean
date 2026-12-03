import Subharmonic.CWCheck4
import Subharmonic.CWThreePointPoly

namespace Subharmonic
open CWThreePoint CWPolynomial

/-- The degree-4 energy of the orthogonal pentagons is minimal among all ten-site unit clouds. -/
theorem moment_4_certified {X : Cloud} (hu : UnitCloud X) :
    0 ≤ delta X (fun z => z^4) :=
  let he : eval CWRoot4.polynomial = CWRoot4.F :=
    funext fun u => funext fun v => funext fun w => CWRoot4.eval_polynomial u v w
  moment_of_check (he.symm ▸ CWRoot4.positive) (fun _ _ _ => CWLocal4.S_nonneg)
    CWCheck4.identical hu

#print axioms moment_4_certified
end Subharmonic
