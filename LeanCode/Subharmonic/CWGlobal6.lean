import Subharmonic.CWDirectCheck6
import Subharmonic.CWVerified4
import Subharmonic.CWVerified5

namespace Subharmonic
open CWPolynomial CWThreePoint

/-- The exact global dual certificate gives the sixth-power comparison at
every ten-site unit cloud, including clouds with coincident sites. -/
theorem moment_6_certified {X : Cloud} (hu : UnitCloud X) :
    0 ≤ delta X (fun z => z^6) :=
  moment_of_identity 6 (eval CWDirectRootCompact6.poly) (eval CWDirectLocal6.S)
    CWDirectRootCompact6.positive (fun _ _ _ => CWDirectLocal6.S_nonneg)
    (fun u v t => by
      simpa only [eval_targetPoly, eval_add, eval_cyclicPoly, eval_symPoly] using
        CWDirectCheck6.identical u v t) hu

/-- The three checked duals supply the entire Cohn–Woo input of the subharmonic theorem. -/
theorem certified_cohnWoo : CohnWooDistinct :=
  cohnWoo_of_three_bounds (fun _ => moment_4_certified) (fun _ => moment_5_certified)
    (fun _ => moment_6_certified)

#print axioms moment_6_certified
#print axioms certified_cohnWoo
end Subharmonic
