import RieszProof.CellWindowData.G031
import RieszProof.CellWindowData.G032

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W2
def row : Window := (windows .EP2P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0315, p0317, p0319, p0321] t else ![p0314, p0316, p0318, p0320] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2 row t.val u = true := by decide +kernel
end EP2P2W2

end
end Riesz10S3.CellCert.WindowPoly
