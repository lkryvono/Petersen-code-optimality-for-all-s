import RieszProof.CellWindowData.G107

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2W0
def row : Window := (windows .EC5P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool) : Payload := if u then ![p1071, p1071, p1073, p1075, p1075, p1075, p1075] t else ![p1070, p1070, p1072, p1074, p1074, p1074, p1074] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P2 row t.val u = true := by decide +kernel
end EC5P2W0

end
end Riesz10S3.CellCert.WindowPoly
