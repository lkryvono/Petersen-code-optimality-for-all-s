import RieszProof.CellWindowData.G048
import RieszProof.CellWindowData.G049

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W4
def row : Window := (windows .EP3P3P2P2)[4]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0487, p0487, p0489, p0491, p0491, p0491, p0491, p0491, p0491] t else ![p0486, p0486, p0488, p0490, p0490, p0490, p0490, p0490, p0490] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2P2 row t.val u = true := by decide +kernel
end EP3P3P2P2W4

end
end Riesz10S3.CellCert.WindowPoly
