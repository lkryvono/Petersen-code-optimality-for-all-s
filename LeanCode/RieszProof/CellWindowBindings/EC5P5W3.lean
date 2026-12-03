import RieszProof.CellWindowData.G121

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P5W3
def row : Window := (windows .EC5P5)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool) : Payload := if u then ![p1213, p1213, p1213, p1215, p1215, p1215, p1217, p1217, p1217, p1217, p1217] t else ![p1212, p1212, p1212, p1214, p1214, p1214, p1216, p1216, p1216, p1216, p1216] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P5.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P5 row t.val u = true := by decide +kernel
end EC5P5W3

end
end Riesz10S3.CellCert.WindowPoly
