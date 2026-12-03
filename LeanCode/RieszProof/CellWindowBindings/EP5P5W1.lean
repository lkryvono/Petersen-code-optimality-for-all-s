import RieszProof.CellWindowData.G170
import RieszProof.CellWindowData.G171

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P5W1
def row : Window := (windows .EP5P5)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1709, p1709, p1711, p1711, p1713, p1713, p1713, p1713, p1713, p1713, p1713, p1713] t else ![p1708, p1708, p1710, p1710, p1712, p1712, p1712, p1712, p1712, p1712, p1712, p1712] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P5 row t.val u = true := by decide +kernel
end EP5P5W1

end
end Riesz10S3.CellCert.WindowPoly
