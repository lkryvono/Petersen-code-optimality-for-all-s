import RieszProof.CellWindowData.G118

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P4W2
def row : Window := (windows .EC5P4)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P4.cert.nt)) (u : Bool) : Payload := if u then ![p1183, p1183, p1183, p1185, p1185, p1187, p1187, p1187, p1187, p1187, p1187] t else ![p1182, p1182, p1182, p1184, p1184, p1186, p1186, p1186, p1186, p1186, p1186] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P4.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P4 row t.val u = true := by decide +kernel
end EC5P4W2

end
end Riesz10S3.CellCert.WindowPoly
