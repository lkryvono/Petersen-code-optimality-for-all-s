import RieszProof.CellWindowData.G108
import RieszProof.CellWindowData.G109

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2W3
def row : Window := (windows .EC5P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool) : Payload := if u then ![p1089, p1089, p1091, p1093, p1093, p1093, p1093] t else ![p1088, p1088, p1090, p1092, p1092, p1092, p1092] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P2 row t.val u = true := by decide +kernel
end EC5P2W3

end
end Riesz10S3.CellCert.WindowPoly
