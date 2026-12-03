import RieszProof.CellWindowData.G049
import RieszProof.CellWindowData.G050
import RieszProof.CellWindowData.G051
import RieszProof.CellWindowData.G052

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W0
def row : Window := (windows .EP5P2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0493, p0495, p0497, p0499, p0501, p0503, p0505, p0507, p0509, p0511, p0513, p0515, p0517, p0519, p0521] t else ![p0492, p0494, p0496, p0498, p0500, p0502, p0504, p0506, p0508, p0510, p0512, p0514, p0516, p0518, p0520] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
