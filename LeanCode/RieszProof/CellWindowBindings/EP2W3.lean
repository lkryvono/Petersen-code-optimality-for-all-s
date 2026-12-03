import RieszProof.CellWindowData.G027
import RieszProof.CellWindowData.G028

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2W3
def row : Window := (windows .EP2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP2.cert.nt)) (u : Bool) : Payload := if u then ![p0277, p0279, p0281] t else ![p0276, p0278, p0280] t

theorem all_bound : ∀ (t : Fin (Cell.EP2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2 row t.val u = true := by decide +kernel
end EP2W3

end
end Riesz10S3.CellCert.WindowPoly
