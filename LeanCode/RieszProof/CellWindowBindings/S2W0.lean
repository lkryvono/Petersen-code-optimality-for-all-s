import RieszProof.CellWindowData.G022
import RieszProof.CellWindowData.G023

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace S2W0
def row : Window := (windows .S2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.S2.cert.nt)) (u : Bool) : Payload := if u then ![p0229, p0231, p0233] t else ![p0228, p0230, p0232] t

theorem all_bound : ∀ (t : Fin (Cell.S2.cert.nt)) (u : Bool),
    binds (payload t u) .S2 row t.val u = true := by decide +kernel
end S2W0

end
end Riesz10S3.CellCert.WindowPoly
