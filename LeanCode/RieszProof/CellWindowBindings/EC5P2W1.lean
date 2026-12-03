import RieszProof.CellWindowData.G107
import RieszProof.CellWindowData.G108

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2W1
def row : Window := (windows .EC5P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool) : Payload := if u then ![p1077, p1077, p1079, p1081, p1081, p1081, p1081] t else ![p1076, p1076, p1078, p1080, p1080, p1080, p1080] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P2 row t.val u = true := by decide +kernel
end EC5P2W1

end
end Riesz10S3.CellCert.WindowPoly
