import RieszProof.CellWindowData.G139
import RieszProof.CellWindowData.G140

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2P2W2
def row : Window := (windows .EP4P2P2P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1399, p1399, p1399, p1401, p1403, p1403, p1403, p1403] t else ![p1398, p1398, p1398, p1400, p1402, p1402, p1402, p1402] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2P2P2 row t.val u = true := by decide +kernel
end EP4P2P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
