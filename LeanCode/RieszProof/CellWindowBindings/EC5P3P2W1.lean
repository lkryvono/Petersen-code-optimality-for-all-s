import RieszProof.CellWindowData.G113
import RieszProof.CellWindowData.G114
import RieszProof.CellWindowData.G115

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P3P2W1
def row : Window := (windows .EC5P3P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1139, p1141, p1143, p1145, p1147, p1149, p1151, p1153, p1155, p1157] t else ![p1138, p1140, p1142, p1144, p1146, p1148, p1150, p1152, p1154, p1156] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P3P2 row t.val u = true := by decide +kernel
end EC5P3P2W1

end
end Riesz10S3.CellCert.WindowPoly
