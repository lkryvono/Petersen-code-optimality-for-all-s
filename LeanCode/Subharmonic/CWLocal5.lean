import Subharmonic.CWLocal
import Subharmonic.CWData5
import Subharmonic.CWMatrices5

/-! Unrooted local terms of the degree-5 three-point witness. -/
namespace Subharmonic.CWLocal5
open CWPolynomial CWThreePoint CWLocal

def S : Poly :=
  add (add (blockPoly .sos CWMatrices5.sos CWData5.sos_basis)
    (blockPoly .gram CWMatrices5.gram CWData5.gram_basis))
    (blockPoly .disk CWMatrices5.disk CWData5.disk_basis)

theorem S_nonneg {u v t : ℝ} (h : Physical u v t) : 0 ≤ eval S u v t := by
  simpa only [S, eval_add] using
    (add_nonneg (add_nonneg (blockPoly_nonneg .sos _ CWMatrices5.sos_psd CWData5.sos_basis h)
    (blockPoly_nonneg .gram _ CWMatrices5.gram_psd CWData5.gram_basis h))
    (blockPoly_nonneg .disk _ CWMatrices5.disk_psd CWData5.disk_basis h))

end Subharmonic.CWLocal5
