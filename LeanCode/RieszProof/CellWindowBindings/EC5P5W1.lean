import RieszProof.CellWindowData.G120

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P5W1
def row : Window := (windows .EC5P5)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1201, p1201, p1201, p1203, p1203, p1203, p1205, p1205, p1205, p1205, p1205] t else ![p1200, p1200, p1200, p1202, p1202, p1202, p1204, p1204, p1204, p1204, p1204] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P5 row t.val u = true := by decide +kernel
end EC5P5W1

end
end Riesz10S3.CellCert.WindowPoly
