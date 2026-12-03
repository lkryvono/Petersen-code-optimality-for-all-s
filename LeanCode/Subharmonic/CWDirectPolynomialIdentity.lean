import Subharmonic.CWDirectRaw6
import Subharmonic.CWFastOrbit

namespace Subharmonic.CWDirectPolynomialIdentity
open CWPolynomial CWFast CWThreePoint CWDirectRaw6

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked : equal (targetPoly 6) (cyclicRaw rooted ++ symRaw slack) = true := by
  decide +kernel

theorem identity (u v t : ℝ) : eval (targetPoly 6) u v t =
    eval (add (cyclicPoly rooted) (symPoly slack)) u v t := by
  simpa only [eval_append,eval_cyclicRaw,eval_symRaw,eval_add] using equal_sound checked u v t

end Subharmonic.CWDirectPolynomialIdentity
