import RieszProof.CellWindowData.G173
import RieszProof.CellWindowData.G174

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W2
def row : Window := (windows .EP7)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP7.cert.nt)) (u : Bool) : Payload := if u then ![p1739, p1739, p1739, p1741, p1741, p1741, p1743, p1743, p1743, p1743, p1743, p1743, p1743, p1743, p1743, p1743, p1743] t else ![p1738, p1738, p1738, p1740, p1740, p1740, p1742, p1742, p1742, p1742, p1742, p1742, p1742, p1742, p1742, p1742, p1742] t

theorem all_bound : ∀ (t : Fin (Cell.EP7.cert.nt)) (u : Bool),
    binds (payload t u) .EP7 row t.val u = true := by decide +kernel
end EP7W2

end
end Riesz10S3.CellCert.WindowPoly
