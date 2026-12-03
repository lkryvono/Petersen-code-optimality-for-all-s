import RieszProof.CellWindowData.G123
import RieszProof.CellWindowData.G124

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3W3
def row : Window := (windows .EP3)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP3.cert.nt)) (u : Bool) : Payload := if u then ![p1237, p1239, p1241, p1241, p1241] t else ![p1236, p1238, p1240, p1240, p1240] t

theorem all_bound : ∀ (t : Fin (Cell.EP3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3 row t.val u = true := by decide +kernel
end EP3W3

end
end Riesz10S3.CellCert.WindowPoly
