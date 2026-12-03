import RieszProof.CellWindowData.G122

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3W1
def row : Window := (windows .EP3)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP3.cert.nt)) (u : Bool) : Payload := if u then ![p1225, p1227, p1229, p1229, p1229] t else ![p1224, p1226, p1228, p1228, p1228] t

theorem all_bound : ∀ (t : Fin (Cell.EP3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3 row t.val u = true := by decide +kernel
end EP3W1

end
end Riesz10S3.CellCert.WindowPoly
