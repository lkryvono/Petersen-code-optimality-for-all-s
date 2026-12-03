import RieszProof.CellWindowData.G118
import RieszProof.CellWindowData.G119

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P4W3
def row : Window := (windows .EC5P4)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P4.cert.nt)) (u : Bool) : Payload := if u then ![p1189, p1189, p1189, p1191, p1191, p1193, p1193, p1193, p1193, p1193, p1193] t else ![p1188, p1188, p1188, p1190, p1190, p1192, p1192, p1192, p1192, p1192, p1192] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P4.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P4 row t.val u = true := by decide +kernel
end EC5P4W3

end
end Riesz10S3.CellCert.WindowPoly
