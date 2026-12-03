import Subharmonic.CWDirectPolynomialIdentity
import Subharmonic.CWDirectRootCompact6
import Subharmonic.CWDirectLocal6

namespace Subharmonic.CWDirectCheck6
open CWPolynomial CWFast CWThreePoint

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private theorem root_eq : eval CWDirectRaw6.rooted = eval CWDirectRootCompact6.poly :=
  funext fun u => funext fun v => funext fun t => equal_sound
    (by decide +kernel : equal CWDirectRaw6.rooted CWDirectRootCompact6.poly = true) u v t

private theorem local_eq : eval CWDirectRaw6.slack = eval CWDirectLocal6.S :=
  funext fun u => funext fun v => funext fun t => equal_sound
    (by decide +kernel : equal CWDirectRaw6.slack CWDirectLocal6.S = true) u v t

theorem identical (u v t : ℝ) : eval (targetPoly 6) u v t =
    eval (add (cyclicPoly CWDirectRootCompact6.poly) (symPoly CWDirectLocal6.S)) u v t := by
  simpa only [eval_add,eval_cyclicPoly,eval_symPoly,root_eq,local_eq] using
    CWDirectPolynomialIdentity.identity u v t

end Subharmonic.CWDirectCheck6
