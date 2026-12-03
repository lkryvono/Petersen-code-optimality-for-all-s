import RieszProof.CellWindowData.G041
import RieszProof.CellWindowData.G042
import RieszProof.CellWindowData.G043

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W0
def row : Window := (windows .EP3P3P2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0415, p0417, p0419, p0421, p0423, p0425, p0427, p0429, p0431] t else ![p0414, p0416, p0418, p0420, p0422, p0424, p0426, p0428, p0430] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2P2 row t.val u = true := by decide +kernel
end EP3P3P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
