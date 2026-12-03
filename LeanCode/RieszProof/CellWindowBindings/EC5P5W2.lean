import RieszProof.CellWindowData.G120
import RieszProof.CellWindowData.G121

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P5W2
def row : Window := (windows .EC5P5)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1207, p1207, p1207, p1209, p1209, p1209, p1211, p1211, p1211, p1211, p1211] t else ![p1206, p1206, p1206, p1208, p1208, p1208, p1210, p1210, p1210, p1210, p1210] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P5 row t.val u = true := by decide +kernel
end EC5P5W2

end
end Riesz10S3.CellCert.WindowPoly
