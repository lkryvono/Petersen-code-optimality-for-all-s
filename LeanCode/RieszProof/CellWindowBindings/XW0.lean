import RieszProof.CellWindowData.G175

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace XW0
def row : Window := (windows .X)[0]'(by decide +kernel)
def payload (t : Fin (Cell.X.cert.nt)) (u : Bool) : Payload := if u then ![p1751, p1751, p1751, p1753, p1753, p1753, p1755, p1757, p1757, p1757, p1757, p1757] t else ![p1750, p1750, p1750, p1752, p1752, p1752, p1754, p1756, p1756, p1756, p1756, p1756] t

theorem all_bound : ∀ (t : Fin (Cell.X.cert.nt)) (u : Bool),
    binds (payload t u) .X row t.val u = true := by decide +kernel
end XW0

end
end Riesz10S3.CellCert.WindowPoly
