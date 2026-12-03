import RieszProof.CellWindowData.G135
import RieszProof.CellWindowData.G136

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2W3
def row : Window := (windows .EP4P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2.cert.nt)) (u : Bool) : Payload := if u then ![p1357, p1357, p1357, p1359, p1361, p1361, p1361, p1361, p1361, p1361, p1361] t else ![p1356, p1356, p1356, p1358, p1360, p1360, p1360, p1360, p1360, p1360, p1360] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2 row t.val u = true := by decide +kernel
end EP4P2W3

end
end Riesz10S3.CellCert.WindowPoly
