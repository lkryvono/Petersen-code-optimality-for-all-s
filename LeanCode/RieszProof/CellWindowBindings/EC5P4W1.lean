import RieszProof.CellWindowData.G117
import RieszProof.CellWindowData.G118

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P4W1
def row : Window := (windows .EC5P4)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P4.cert.nt)) (u : Bool) : Payload := if u then ![p1177, p1177, p1177, p1179, p1179, p1181, p1181, p1181, p1181, p1181, p1181] t else ![p1176, p1176, p1176, p1178, p1178, p1180, p1180, p1180, p1180, p1180, p1180] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P4.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P4 row t.val u = true := by decide +kernel
end EC5P4W1

end
end Riesz10S3.CellCert.WindowPoly
