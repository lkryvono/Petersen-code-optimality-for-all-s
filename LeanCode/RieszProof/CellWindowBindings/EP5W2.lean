import RieszProof.CellWindowData.G168
import RieszProof.CellWindowData.G169

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W2
def row : Window := (windows .EP5)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP5.cert.nt)) (u : Bool) : Payload := if u then ![p1683, p1685, p1687, p1689, p1691, p1693, p1695, p1693, p1693, p1693] t else ![p1682, p1684, p1686, p1688, p1690, p1692, p1694, p1692, p1692, p1692] t

theorem all_bound : ∀ (t : Fin (Cell.EP5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5 row t.val u = true := by decide +kernel
end EP5W2

end
end Riesz10S3.CellCert.WindowPoly
