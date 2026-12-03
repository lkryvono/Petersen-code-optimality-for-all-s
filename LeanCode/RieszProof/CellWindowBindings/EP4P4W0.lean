import RieszProof.CellWindowData.G161
import RieszProof.CellWindowData.G162

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P4W0
def row : Window := (windows .EP4P4)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P4.cert.nt)) (u : Bool) : Payload := if u then ![p1619, p1619, p1621, p1623, p1623, p1623, p1623, p1623, p1623, p1623] t else ![p1618, p1618, p1620, p1622, p1622, p1622, p1622, p1622, p1622, p1622] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P4.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P4 row t.val u = true := by decide +kernel
end EP4P4W0

end
end Riesz10S3.CellCert.WindowPoly
