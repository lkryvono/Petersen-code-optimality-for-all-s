import RieszProof.CellWindowData.G012
import RieszProof.CellWindowData.G013
import RieszProof.CellWindowData.G014

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W4
def row : Window := (windows .EP5P2)[4]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool) : Payload := if u then ![p0121, p0123, p0125, p0127, p0129, p0131, p0133, p0135, p0137, p0139, p0141, p0143, p0145, p0147, p0149] t else ![p0120, p0122, p0124, p0126, p0128, p0130, p0132, p0134, p0136, p0138, p0140, p0142, p0144, p0146, p0148] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2 row t.val u = true := by decide +kernel
end EP5P2W4

end
end Riesz10S3.CellCert.WindowPoly
