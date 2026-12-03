import RieszProof.CellWindowData.G174

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W3
def row : Window := (windows .EP7)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP7.cert.nt)) (u : Bool) : Payload := if u then ![p1745, p1745, p1745, p1747, p1747, p1747, p1749, p1749, p1749, p1749, p1749, p1749, p1749, p1749, p1749, p1749, p1749] t else ![p1744, p1744, p1744, p1746, p1746, p1746, p1748, p1748, p1748, p1748, p1748, p1748, p1748, p1748, p1748, p1748, p1748] t

theorem all_bound : ∀ (t : Fin (Cell.EP7.cert.nt)) (u : Bool),
    binds (payload t u) .EP7 row t.val u = true := by decide +kernel
end EP7W3

end
end Riesz10S3.CellCert.WindowPoly
