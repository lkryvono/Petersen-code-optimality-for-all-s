import RieszProof.CellWindowData.G140

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2P2W3
def row : Window := (windows .EP4P2P2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1405, p1405, p1405, p1407, p1409, p1409, p1409, p1409] t else ![p1404, p1404, p1404, p1406, p1408, p1408, p1408, p1408] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2P2P2 row t.val u = true := by decide +kernel
end EP4P2P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
