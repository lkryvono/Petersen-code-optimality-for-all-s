import RieszProof.CellWindowData.G108

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2W2
def row : Window := (windows .EC5P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool) : Payload := if u then ![p1083, p1083, p1085, p1087, p1087, p1087, p1087] t else ![p1082, p1082, p1084, p1086, p1086, p1086, p1086] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P2 row t.val u = true := by decide +kernel
end EC5P2W2

end
end Riesz10S3.CellCert.WindowPoly
