import RieszProof.CellWindowData.G009
import RieszProof.CellWindowData.G010
import RieszProof.CellWindowData.G011

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W3
def row : Window := (windows .EP5P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool) : Payload := if u then ![p0091, p0093, p0095, p0097, p0099, p0101, p0103, p0105, p0107, p0109, p0111, p0113, p0115, p0117, p0119] t else ![p0090, p0092, p0094, p0096, p0098, p0100, p0102, p0104, p0106, p0108, p0110, p0112, p0114, p0116, p0118] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2 row t.val u = true := by decide +kernel
end EP5P2W3

end
end Riesz10S3.CellCert.WindowPoly
