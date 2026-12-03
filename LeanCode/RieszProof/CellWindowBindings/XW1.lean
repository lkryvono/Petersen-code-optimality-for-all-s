import RieszProof.CellWindowData.G175
import RieszProof.CellWindowData.G176

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace XW1
def row : Window := (windows .X)[1]'(by decide +kernel)
def payload (t : Fin (Cell.X.cert.nt)) (u : Bool) : Payload := if u then ![p1759, p1759, p1759, p1761, p1761, p1761, p1763, p1765, p1765, p1765, p1765, p1765] t else ![p1758, p1758, p1758, p1760, p1760, p1760, p1762, p1764, p1764, p1764, p1764, p1764] t

theorem all_bound : ∀ (t : Fin (Cell.X.cert.nt)) (u : Bool),
    binds (payload t u) .X row t.val u = true := by decide +kernel
end XW1

end
end Riesz10S3.CellCert.WindowPoly
