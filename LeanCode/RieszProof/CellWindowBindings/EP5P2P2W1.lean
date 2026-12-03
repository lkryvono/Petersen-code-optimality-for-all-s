import RieszProof.CellWindowData.G052
import RieszProof.CellWindowData.G053
import RieszProof.CellWindowData.G054
import RieszProof.CellWindowData.G055

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W1
def row : Window := (windows .EP5P2P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0523, p0525, p0527, p0529, p0531, p0533, p0535, p0537, p0539, p0541, p0543, p0545, p0547, p0549, p0551] t else ![p0522, p0524, p0526, p0528, p0530, p0532, p0534, p0536, p0538, p0540, p0542, p0544, p0546, p0548, p0550] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
