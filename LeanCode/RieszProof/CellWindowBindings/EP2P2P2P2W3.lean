import RieszProof.CellWindowData.G040
import RieszProof.CellWindowData.G041

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2P2P2W3
def row : Window := (windows .EP2P2P2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0407, p0409, p0411, p0413] t else ![p0406, p0408, p0410, p0412] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2P2P2 row t.val u = true := by decide +kernel
end EP2P2P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
