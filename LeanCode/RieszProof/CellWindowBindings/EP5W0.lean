import RieszProof.CellWindowData.G164
import RieszProof.CellWindowData.G165
import RieszProof.CellWindowData.G166

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W0
def row : Window := (windows .EP5)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP5.cert.nt)) (u : Bool) : Payload := if u then ![p1643, p1645, p1647, p1649, p1651, p1653, p1655, p1657, p1659, p1661] t else ![p1642, p1644, p1646, p1648, p1650, p1652, p1654, p1656, p1658, p1660] t

theorem all_bound : ∀ (t : Fin (Cell.EP5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5 row t.val u = true := by decide +kernel
end EP5W0

end
end Riesz10S3.CellCert.WindowPoly
