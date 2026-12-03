import RieszProof.CellWindowData.G119

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P5W0
def row : Window := (windows .EC5P5)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1195, p1195, p1195, p1197, p1197, p1197, p1199, p1199, p1199, p1199, p1199] t else ![p1194, p1194, p1194, p1196, p1196, p1196, p1198, p1198, p1198, p1198, p1198] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P5 row t.val u = true := by decide +kernel
end EC5P5W0

end
end Riesz10S3.CellCert.WindowPoly
