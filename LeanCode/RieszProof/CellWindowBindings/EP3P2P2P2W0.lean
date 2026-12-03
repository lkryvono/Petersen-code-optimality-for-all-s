import RieszProof.CellWindowData.G126
import RieszProof.CellWindowData.G127

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2P2W0
def row : Window := (windows .EP3P2P2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1267, p1267, p1269, p1271, p1271, p1271, p1271, p1271, p1271] t else ![p1266, p1266, p1268, p1270, p1270, p1270, p1270, p1270, p1270] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2P2P2 row t.val u = true := by decide +kernel
end EP3P2P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
