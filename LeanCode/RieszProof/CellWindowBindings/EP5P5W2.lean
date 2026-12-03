import RieszProof.CellWindowData.G171

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P5W2
def row : Window := (windows .EP5P5)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1715, p1715, p1717, p1717, p1719, p1719, p1719, p1719, p1719, p1719, p1719, p1719] t else ![p1714, p1714, p1716, p1716, p1718, p1718, p1718, p1718, p1718, p1718, p1718, p1718] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P5 row t.val u = true := by decide +kernel
end EP5P5W2

end
end Riesz10S3.CellCert.WindowPoly
