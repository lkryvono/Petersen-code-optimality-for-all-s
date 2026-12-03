import RieszProof.CellWindowData.G116

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P3P2W3
def row : Window := (windows .EC5P3P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1165, p1165, p1165, p1167, p1167, p1169, p1169, p1169, p1169, p1169] t else ![p1164, p1164, p1164, p1166, p1166, p1168, p1168, p1168, p1168, p1168] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P3P2 row t.val u = true := by decide +kernel
end EC5P3P2W3

end
end Riesz10S3.CellCert.WindowPoly
