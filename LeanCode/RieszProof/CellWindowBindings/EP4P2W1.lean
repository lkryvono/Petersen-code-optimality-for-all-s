import RieszProof.CellWindowData.G134

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2W1
def row : Window := (windows .EP4P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2.cert.nt)) (u : Bool) : Payload := if u then ![p1345, p1345, p1345, p1347, p1349, p1349, p1349, p1349, p1349, p1349, p1349] t else ![p1344, p1344, p1344, p1346, p1348, p1348, p1348, p1348, p1348, p1348, p1348] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2 row t.val u = true := by decide +kernel
end EP4P2W1

end
end Riesz10S3.CellCert.WindowPoly
