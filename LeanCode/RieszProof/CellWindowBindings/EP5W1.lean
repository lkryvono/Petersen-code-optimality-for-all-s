import RieszProof.CellWindowData.G166
import RieszProof.CellWindowData.G167
import RieszProof.CellWindowData.G168

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W1
def row : Window := (windows .EP5)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP5.cert.nt)) (u : Bool) : Payload := if u then ![p1663, p1665, p1667, p1669, p1671, p1673, p1675, p1677, p1679, p1681] t else ![p1662, p1664, p1666, p1668, p1670, p1672, p1674, p1676, p1678, p1680] t

theorem all_bound : ∀ (t : Fin (Cell.EP5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5 row t.val u = true := by decide +kernel
end EP5W1

end
end Riesz10S3.CellCert.WindowPoly
