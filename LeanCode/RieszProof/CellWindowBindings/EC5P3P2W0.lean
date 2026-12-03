import RieszProof.CellWindowData.G111
import RieszProof.CellWindowData.G112
import RieszProof.CellWindowData.G113

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P3P2W0
def row : Window := (windows .EC5P3P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1119, p1121, p1123, p1125, p1127, p1129, p1131, p1133, p1135, p1137] t else ![p1118, p1120, p1122, p1124, p1126, p1128, p1130, p1132, p1134, p1136] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P3P2 row t.val u = true := by decide +kernel
end EC5P3P2W0

end
end Riesz10S3.CellCert.WindowPoly
