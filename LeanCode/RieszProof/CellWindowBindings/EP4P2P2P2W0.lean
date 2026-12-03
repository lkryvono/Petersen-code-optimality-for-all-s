import RieszProof.CellWindowData.G138
import RieszProof.CellWindowData.G139

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2P2W0
def row : Window := (windows .EP4P2P2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1387, p1387, p1387, p1389, p1391, p1391, p1391, p1391] t else ![p1386, p1386, p1386, p1388, p1390, p1390, p1390, p1390] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2P2P2 row t.val u = true := by decide +kernel
end EP4P2P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
