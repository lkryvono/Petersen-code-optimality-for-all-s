import RieszProof.CellWindowData.G045
import RieszProof.CellWindowData.G046

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W2
def row : Window := (windows .EP3P3P2P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0451, p0453, p0455, p0457, p0459, p0461, p0463, p0465, p0467] t else ![p0450, p0452, p0454, p0456, p0458, p0460, p0462, p0464, p0466] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2P2 row t.val u = true := by decide +kernel
end EP3P3P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
