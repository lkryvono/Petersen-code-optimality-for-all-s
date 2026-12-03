import RieszProof.CellWindowData.G170

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P5W0
def row : Window := (windows .EP5P5)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1703, p1703, p1705, p1705, p1707, p1707, p1707, p1707, p1707, p1707, p1707, p1707] t else ![p1702, p1702, p1704, p1704, p1706, p1706, p1706, p1706, p1706, p1706, p1706, p1706] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P5 row t.val u = true := by decide +kernel
end EP5P5W0

end
end Riesz10S3.CellCert.WindowPoly
