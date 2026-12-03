import RieszProof.CellWindowData.G064
import RieszProof.CellWindowData.G065
import RieszProof.CellWindowData.G066
import RieszProof.CellWindowData.G067

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W5
def row : Window := (windows .EP5P2P2)[5]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0643, p0645, p0647, p0649, p0651, p0653, p0655, p0657, p0659, p0661, p0663, p0665, p0667, p0669, p0671] t else ![p0642, p0644, p0646, p0648, p0650, p0652, p0654, p0656, p0658, p0660, p0662, p0664, p0666, p0668, p0670] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W5

end
end Riesz10S3.CellCert.WindowPoly
