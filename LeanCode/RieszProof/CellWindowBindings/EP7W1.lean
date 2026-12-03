import RieszProof.CellWindowData.G173

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W1
def row : Window := (windows .EP7)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP7.cert.nt)) (u : Bool) : Payload := if u then ![p1733, p1733, p1733, p1735, p1735, p1735, p1737, p1737, p1737, p1737, p1737, p1737, p1737, p1737, p1737, p1737, p1737] t else ![p1732, p1732, p1732, p1734, p1734, p1734, p1736, p1736, p1736, p1736, p1736, p1736, p1736, p1736, p1736, p1736, p1736] t

theorem all_bound : ∀ (t : Fin (Cell.EP7.cert.nt)) (u : Bool),
    binds (payload t u) .EP7 row t.val u = true := by decide +kernel
end EP7W1

end
end Riesz10S3.CellCert.WindowPoly
