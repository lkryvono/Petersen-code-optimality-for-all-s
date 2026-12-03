import RieszProof.CellWindowData.G110

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2P2W1
def row : Window := (windows .EC5P2P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1101, p1101, p1103, p1105, p1105, p1105, p1105] t else ![p1100, p1100, p1102, p1104, p1104, p1104, p1104] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P2P2 row t.val u = true := by decide +kernel
end EC5P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
