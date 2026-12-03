import RieszProof.CellWindowData.G137

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2W2
def row : Window := (windows .EP4P2P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1375, p1375, p1375, p1377, p1379, p1379, p1379, p1379, p1379, p1379, p1379, p1379] t else ![p1374, p1374, p1374, p1376, p1378, p1378, p1378, p1378, p1378, p1378, p1378, p1378] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2P2 row t.val u = true := by decide +kernel
end EP4P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
