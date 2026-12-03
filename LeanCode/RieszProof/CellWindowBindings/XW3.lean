import RieszProof.CellWindowData.G177
import RieszProof.CellWindowData.G178

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace XW3
def row : Window := (windows .X)[3]'(by decide +kernel)
def payload (t : Fin (Cell.X.cert.nt)) (u : Bool) : Payload := if u then ![p1775, p1775, p1775, p1777, p1777, p1777, p1779, p1781, p1781, p1781, p1781, p1781] t else ![p1774, p1774, p1774, p1776, p1776, p1776, p1778, p1780, p1780, p1780, p1780, p1780] t

theorem all_bound : ∀ (t : Fin (Cell.X.cert.nt)) (u : Bool),
    binds (payload t u) .X row t.val u = true := by decide +kernel
end XW3

end
end Riesz10S3.CellCert.WindowPoly
