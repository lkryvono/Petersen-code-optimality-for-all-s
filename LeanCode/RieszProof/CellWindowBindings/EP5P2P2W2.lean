import RieszProof.CellWindowData.G055
import RieszProof.CellWindowData.G056
import RieszProof.CellWindowData.G057
import RieszProof.CellWindowData.G058

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W2
def row : Window := (windows .EP5P2P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0553, p0555, p0557, p0559, p0561, p0563, p0565, p0567, p0569, p0571, p0573, p0575, p0577, p0579, p0581] t else ![p0552, p0554, p0556, p0558, p0560, p0562, p0564, p0566, p0568, p0570, p0572, p0574, p0576, p0578, p0580] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
