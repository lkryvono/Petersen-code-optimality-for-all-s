import RieszProof.CellWindowData.G127

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2P2W1
def row : Window := (windows .EP3P2P2P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1273, p1273, p1275, p1277, p1277, p1277, p1277, p1277, p1277] t else ![p1272, p1272, p1274, p1276, p1276, p1276, p1276, p1276, p1276] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2P2P2 row t.val u = true := by decide +kernel
end EP3P2P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
