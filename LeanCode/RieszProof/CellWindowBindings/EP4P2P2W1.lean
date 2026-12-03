import RieszProof.CellWindowData.G136
import RieszProof.CellWindowData.G137

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2W1
def row : Window := (windows .EP4P2P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1369, p1369, p1369, p1371, p1373, p1373, p1373, p1373, p1373, p1373, p1373, p1373] t else ![p1368, p1368, p1368, p1370, p1372, p1372, p1372, p1372, p1372, p1372, p1372, p1372] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2P2 row t.val u = true := by decide +kernel
end EP4P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
