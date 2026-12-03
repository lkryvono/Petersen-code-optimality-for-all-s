import RieszProof.CellWindowData.G110
import RieszProof.CellWindowData.G111

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2P2W2
def row : Window := (windows .EC5P2P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EC5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1107, p1107, p1109, p1111, p1111, p1111, p1111] t else ![p1106, p1106, p1108, p1110, p1110, p1110, p1110] t

theorem all_bound : ∀ (t : Fin (Cell.EC5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EC5P2P2 row t.val u = true := by decide +kernel
end EC5P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
