import RieszProof.CellWindowData.G037
import RieszProof.CellWindowData.G038

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2P2W3
def row : Window := (windows .EP2P2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0375, p0377, p0379, p0381] t else ![p0374, p0376, p0378, p0380] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2P2 row t.val u = true := by decide +kernel
end EP2P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
