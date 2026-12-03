import RieszProof.CellWindowData.G129
import RieszProof.CellWindowData.G130

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3W1
def row : Window := (windows .EP3P3)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool) : Payload := if u then ![p1297, p1299, p1301, p1301, p1301, p1301, p1301, p1301] t else ![p1296, p1298, p1300, p1300, p1300, p1300, p1300, p1300] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3 row t.val u = true := by decide +kernel
end EP3P3W1

end
end Riesz10S3.CellCert.WindowPoly
