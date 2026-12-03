import Subharmonic.CWLocal
import Subharmonic.CWData4
import Subharmonic.CWMatrices4

/-! Unrooted local terms of the degree-4 three-point witness. -/
namespace Subharmonic.CWLocal4
open CWPolynomial CWThreePoint CWLocal

def S : Poly :=
  add (add (blockPoly .sos CWMatrices4.sos CWData4.sos_basis)
    (blockPoly .gram CWMatrices4.gram CWData4.gram_basis))
    (blockPoly .disk CWMatrices4.disk CWData4.disk_basis)

theorem S_nonneg {u v t : ℝ} (h : Physical u v t) : 0 ≤ eval S u v t := by
  simpa only [S, eval_add] using
    (add_nonneg (add_nonneg (blockPoly_nonneg .sos _ CWMatrices4.sos_psd CWData4.sos_basis h)
    (blockPoly_nonneg .gram _ CWMatrices4.gram_psd CWData4.gram_basis h))
    (blockPoly_nonneg .disk _ CWMatrices4.disk_psd CWData4.disk_basis h))

end Subharmonic.CWLocal4
