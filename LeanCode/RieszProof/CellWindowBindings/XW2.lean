import RieszProof.CellWindowData.G176
import RieszProof.CellWindowData.G177

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace XW2
def row : Window := (windows .X)[2]'(by decide +kernel)
def payload (t : Fin (Cell.X.cert.nt)) (u : Bool) : Payload := if u then ![p1767, p1767, p1767, p1769, p1769, p1769, p1771, p1773, p1773, p1773, p1773, p1773] t else ![p1766, p1766, p1766, p1768, p1768, p1768, p1770, p1772, p1772, p1772, p1772, p1772] t

theorem all_bound : ∀ (t : Fin (Cell.X.cert.nt)) (u : Bool),
    binds (payload t u) .X row t.val u = true := by decide +kernel
end XW2

end
end Riesz10S3.CellCert.WindowPoly
