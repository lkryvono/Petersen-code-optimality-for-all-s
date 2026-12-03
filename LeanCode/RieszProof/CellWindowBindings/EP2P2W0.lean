import RieszProof.CellWindowData.G029
import RieszProof.CellWindowData.G030

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W0
def row : Window := (windows .EP2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0299, p0301, p0303, p0305] t else ![p0298, p0300, p0302, p0304] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2 row t.val u = true := by decide +kernel
end EP2P2W0

end
end Riesz10S3.CellCert.WindowPoly
