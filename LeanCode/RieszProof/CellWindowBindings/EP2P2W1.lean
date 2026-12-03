import RieszProof.CellWindowData.G030
import RieszProof.CellWindowData.G031

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W1
def row : Window := (windows .EP2P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0307, p0309, p0311, p0313] t else ![p0306, p0308, p0310, p0312] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2 row t.val u = true := by decide +kernel
end EP2P2W1

end
end Riesz10S3.CellCert.WindowPoly
