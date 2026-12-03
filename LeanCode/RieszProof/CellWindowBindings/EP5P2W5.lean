import RieszProof.CellWindowData.G015
import RieszProof.CellWindowData.G016
import RieszProof.CellWindowData.G017

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W5
def row : Window := (windows .EP5P2)[5]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool) : Payload := if u then ![p0151, p0153, p0155, p0157, p0159, p0161, p0163, p0165, p0167, p0169, p0171, p0173, p0175, p0177, p0179] t else ![p0150, p0152, p0154, p0156, p0158, p0160, p0162, p0164, p0166, p0168, p0170, p0172, p0174, p0176, p0178] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2 row t.val u = true := by decide +kernel
end EP5P2W5

end
end Riesz10S3.CellCert.WindowPoly
