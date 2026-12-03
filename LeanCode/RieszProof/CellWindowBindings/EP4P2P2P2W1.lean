import RieszProof.CellWindowData.G139

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2P2W1
def row : Window := (windows .EP4P2P2P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1393, p1393, p1393, p1395, p1397, p1397, p1397, p1397] t else ![p1392, p1392, p1392, p1394, p1396, p1396, p1396, p1396] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2P2P2 row t.val u = true := by decide +kernel
end EP4P2P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
