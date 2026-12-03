import RieszProof.CellWindowData.G163
import RieszProof.CellWindowData.G164

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P4W3
def row : Window := (windows .EP4P4)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P4.cert.nt)) (u : Bool) : Payload := if u then ![p1637, p1637, p1639, p1641, p1641, p1641, p1641, p1641, p1641, p1641] t else ![p1636, p1636, p1638, p1640, p1640, p1640, p1640, p1640, p1640, p1640] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P4.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P4 row t.val u = true := by decide +kernel
end EP4P4W3

end
end Riesz10S3.CellCert.WindowPoly
