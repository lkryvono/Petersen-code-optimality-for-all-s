import RieszProof.CellWindowData.G061
import RieszProof.CellWindowData.G062
import RieszProof.CellWindowData.G063
import RieszProof.CellWindowData.G064

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W4
def row : Window := (windows .EP5P2P2)[4]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0613, p0615, p0617, p0619, p0621, p0623, p0625, p0627, p0629, p0631, p0633, p0635, p0637, p0639, p0641] t else ![p0612, p0614, p0616, p0618, p0620, p0622, p0624, p0626, p0628, p0630, p0632, p0634, p0636, p0638, p0640] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W4

end
end Riesz10S3.CellCert.WindowPoly
