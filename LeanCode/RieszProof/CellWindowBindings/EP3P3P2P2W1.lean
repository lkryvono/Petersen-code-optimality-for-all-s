import RieszProof.CellWindowData.G043
import RieszProof.CellWindowData.G044

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W1
def row : Window := (windows .EP3P3P2P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0433, p0435, p0437, p0439, p0441, p0443, p0445, p0447, p0449] t else ![p0432, p0434, p0436, p0438, p0440, p0442, p0444, p0446, p0448] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2P2 row t.val u = true := by decide +kernel
end EP3P3P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
