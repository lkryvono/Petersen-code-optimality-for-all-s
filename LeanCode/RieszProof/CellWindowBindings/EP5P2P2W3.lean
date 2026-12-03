import RieszProof.CellWindowData.G058
import RieszProof.CellWindowData.G059
import RieszProof.CellWindowData.G060
import RieszProof.CellWindowData.G061

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W3
def row : Window := (windows .EP5P2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0583, p0585, p0587, p0589, p0591, p0593, p0595, p0597, p0599, p0601, p0603, p0605, p0607, p0609, p0611] t else ![p0582, p0584, p0586, p0588, p0590, p0592, p0594, p0596, p0598, p0600, p0602, p0604, p0606, p0608, p0610] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P2P2 row t.val u = true := by decide +kernel
end EP5P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
