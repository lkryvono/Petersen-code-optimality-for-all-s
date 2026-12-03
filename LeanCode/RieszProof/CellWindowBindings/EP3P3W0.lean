import RieszProof.CellWindowData.G129

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3W0
def row : Window := (windows .EP3P3)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool) : Payload := if u then ![p1291, p1293, p1295, p1295, p1295, p1295, p1295, p1295] t else ![p1290, p1292, p1294, p1294, p1294, p1294, p1294, p1294] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3 row t.val u = true := by decide +kernel
end EP3P3W0

end
end Riesz10S3.CellCert.WindowPoly
