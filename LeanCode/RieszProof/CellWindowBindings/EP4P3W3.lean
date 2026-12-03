import RieszProof.CellWindowData.G150

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W3
def row : Window := (windows .EP4P3)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool) : Payload := if u then ![p1501, p1501, p1501, p1503, p1503, p1505, p1505, p1505, p1505, p1505, p1505, p1505, p1505, p1505, p1505] t else ![p1500, p1500, p1500, p1502, p1502, p1504, p1504, p1504, p1504, p1504, p1504, p1504, p1504, p1504, p1504] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P3 row t.val u = true := by decide +kernel
end EP4P3W3

end
end Riesz10S3.CellCert.WindowPoly
