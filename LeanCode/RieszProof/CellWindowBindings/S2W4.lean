import RieszProof.CellWindowData.G025

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace S2W4
def row : Window := (windows .S2)[4]'(by decide +kernel)
def payload (t : Fin (Cell.S2.cert.nt)) (u : Bool) : Payload := if u then ![p0253, p0255, p0257] t else ![p0252, p0254, p0256] t

theorem all_bound : ∀ (t : Fin (Cell.S2.cert.nt)) (u : Bool),
    binds (payload t u) .S2 row t.val u = true := by decide +kernel
end S2W4

end
end Riesz10S3.CellCert.WindowPoly
