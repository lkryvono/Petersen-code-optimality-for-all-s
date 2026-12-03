import RieszProof.CellWindowData.G003
import RieszProof.CellWindowData.G004
import RieszProof.CellWindowData.G005

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W1
def row : Window := (windows .EP5P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool) : Payload := if u then ![p0031, p0033, p0035, p0037, p0039, p0041, p0043, p0045, p0047, p0049, p0051, p0053, p0055, p0057, p0059] t else ![p0030, p0032, p0034, p0036, p0038, p0040, p0042, p0044, p0046, p0048, p0050, p0052, p0054, p0056, p0058] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2 row t.val u = true := by decide +kernel
end EP5P2W1

end
end Riesz10S3.CellCert.WindowPoly
