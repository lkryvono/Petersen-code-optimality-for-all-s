import RieszProof.CellWindowData.G163

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P4W2
def row : Window := (windows .EP4P4)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P4.cert.nt)) (u : Bool) : Payload := if u then ![p1631, p1631, p1633, p1635, p1635, p1635, p1635, p1635, p1635, p1635] t else ![p1630, p1630, p1632, p1634, p1634, p1634, p1634, p1634, p1634, p1634] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P4.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P4 row t.val u = true := by decide +kernel
end EP4P4W2

end
end Riesz10S3.CellCert.WindowPoly
