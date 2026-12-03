import RieszProof.CellWindowData.G172
import RieszProof.CellWindowData.G173

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W0
def row : Window := (windows .EP7)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP7.cert.nt)) (u : Bool) : Payload := if u then ![p1727, p1727, p1727, p1729, p1729, p1729, p1731, p1731, p1731, p1731, p1731, p1731, p1731, p1731, p1731, p1731, p1731] t else ![p1726, p1726, p1726, p1728, p1728, p1728, p1730, p1730, p1730, p1730, p1730, p1730, p1730, p1730, p1730, p1730, p1730] t

theorem all_bound : ∀ (t : Fin (Cell.EP7.cert.nt)) (u : Bool),
    binds (payload t u) .EP7 row t.val u = true := by decide +kernel
end EP7W0

end
end Riesz10S3.CellCert.WindowPoly
