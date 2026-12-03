import RieszProof.CellWindowData.G127
import RieszProof.CellWindowData.G128

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2P2W2
def row : Window := (windows .EP3P2P2P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1279, p1279, p1281, p1283, p1283, p1283, p1283, p1283, p1283] t else ![p1278, p1278, p1280, p1282, p1282, p1282, p1282, p1282, p1282] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2P2P2 row t.val u = true := by decide +kernel
end EP3P2P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
