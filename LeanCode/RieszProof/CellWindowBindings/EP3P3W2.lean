import RieszProof.CellWindowData.G130

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3W2
def row : Window := (windows .EP3P3)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool) : Payload := if u then ![p1303, p1305, p1307, p1307, p1307, p1307, p1307, p1307] t else ![p1302, p1304, p1306, p1306, p1306, p1306, p1306, p1306] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3 row t.val u = true := by decide +kernel
end EP3P3W2

end
end Riesz10S3.CellCert.WindowPoly
