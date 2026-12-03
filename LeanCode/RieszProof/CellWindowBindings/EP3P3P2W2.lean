import RieszProof.CellWindowData.G132
import RieszProof.CellWindowData.G133

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2W2
def row : Window := (windows .EP3P3P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1327, p1327, p1329, p1331, p1331, p1331, p1331, p1331, p1331, p1331, p1331, p1331] t else ![p1326, p1326, p1328, p1330, p1330, p1330, p1330, p1330, p1330, p1330, p1330, p1330] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2 row t.val u = true := by decide +kernel
end EP3P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
