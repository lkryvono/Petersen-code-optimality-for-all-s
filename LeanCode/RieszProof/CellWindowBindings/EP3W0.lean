import RieszProof.CellWindowData.G121
import RieszProof.CellWindowData.G122

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3W0
def row : Window := (windows .EP3)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP3.cert.nt)) (u : Bool) : Payload := if u then ![p1219, p1221, p1223, p1223, p1223] t else ![p1218, p1220, p1222, p1222, p1222] t

theorem all_bound : ∀ (t : Fin (Cell.EP3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3 row t.val u = true := by decide +kernel
end EP3W0

end
end Riesz10S3.CellCert.WindowPoly
