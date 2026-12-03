import RieszProof.CellWindowData.G070
import RieszProof.CellWindowData.G071
import RieszProof.CellWindowData.G072
import RieszProof.CellWindowData.G073

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W7
def row : Window := (windows .EP5P2P2)[7]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0703, p0705, p0707, p0709, p0711, p0713, p0715, p0717, p0719, p0721, p0723, p0725, p0727, p0729, p0731] t else ![p0702, p0704, p0706, p0708, p0710, p0712, p0714, p0716, p0718, p0720, p0722, p0724, p0726, p0728, p0730] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W7

end
end Riesz10S3.CellCert.WindowPoly
