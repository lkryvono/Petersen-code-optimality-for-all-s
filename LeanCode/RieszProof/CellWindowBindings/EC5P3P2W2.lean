import RieszProof.CellWindowData.G115
import RieszProof.CellWindowData.G116

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P3P2W2
def row : Window := (windows .EC5P3P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1159, p1159, p1159, p1161, p1161, p1163, p1163, p1163, p1163, p1163] t else ![p1158, p1158, p1158, p1160, p1160, p1162, p1162, p1162, p1162, p1162] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P3P2 row t.val u = true := by decide +kernel
end EC5P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
