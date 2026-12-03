import RieszProof.CellWindowData.G172

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P5W3
def row : Window := (windows .EP5P5)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1721, p1721, p1723, p1723, p1725, p1725, p1725, p1725, p1725, p1725, p1725, p1725] t else ![p1720, p1720, p1722, p1722, p1724, p1724, p1724, p1724, p1724, p1724, p1724, p1724] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P5 row t.val u = true := by decide +kernel
end EP5P5W3

end
end Riesz10S3.CellCert.WindowPoly
