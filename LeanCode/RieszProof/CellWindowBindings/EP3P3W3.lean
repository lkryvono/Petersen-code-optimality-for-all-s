import RieszProof.CellWindowData.G130
import RieszProof.CellWindowData.G131

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3W3
def row : Window := (windows .EP3P3)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool) : Payload := if u then ![p1309, p1311, p1313, p1313, p1313, p1313, p1313, p1313] t else ![p1308, p1310, p1312, p1312, p1312, p1312, p1312, p1312] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3 row t.val u = true := by decide +kernel
end EP3P3W3

end
end Riesz10S3.CellCert.WindowPoly
