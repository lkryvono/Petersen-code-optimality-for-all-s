import RieszProof.CellWindowData.G033
import RieszProof.CellWindowData.G034

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W5
def row : Window := (windows .EP2P2)[5]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0339, p0341, p0343, p0345] t else ![p0338, p0340, p0342, p0344] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2 row t.val u = true := by decide +kernel
end EP2P2W5

end
end Riesz10S3.CellCert.WindowPoly
