import RieszProof.CellWindowData.G018
import RieszProof.CellWindowData.G019
import RieszProof.CellWindowData.G020

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W6
def row : Window := (windows .EP5P2)[6]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool) : Payload := if u then ![p0181, p0183, p0185, p0187, p0189, p0191, p0193, p0193, p0195, p0197, p0199, p0201, p0203, p0193, p0193] t else ![p0180, p0182, p0184, p0186, p0188, p0190, p0192, p0192, p0194, p0196, p0198, p0200, p0202, p0192, p0192] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2 row t.val u = true := by decide +kernel
end EP5P2W6

end
end Riesz10S3.CellCert.WindowPoly
