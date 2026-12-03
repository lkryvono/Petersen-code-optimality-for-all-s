import RieszProof.CellWindowData.G111

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2P2W3
def row : Window := (windows .EC5P2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1113, p1113, p1115, p1117, p1117, p1117, p1117] t else ![p1112, p1112, p1114, p1116, p1116, p1116, p1116] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P2P2 row t.val u = true := by decide +kernel
end EC5P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
