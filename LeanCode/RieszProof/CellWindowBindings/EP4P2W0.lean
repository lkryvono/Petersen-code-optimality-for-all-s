import RieszProof.CellWindowData.G133
import RieszProof.CellWindowData.G134

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2W0
def row : Window := (windows .EP4P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2.cert.nt)) (u : Bool) : Payload := if u then ![p1339, p1339, p1339, p1341, p1343, p1343, p1343, p1343, p1343, p1343, p1343] t else ![p1338, p1338, p1338, p1340, p1342, p1342, p1342, p1342, p1342, p1342, p1342] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2 row t.val u = true := by decide +kernel
end EP4P2W0

end
end Riesz10S3.CellCert.WindowPoly
