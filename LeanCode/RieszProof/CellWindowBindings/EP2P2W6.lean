import RieszProof.CellWindowData.G034

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W6
def row : Window := (windows .EP2P2)[6]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0347, p0349, p0349, p0349] t else ![p0346, p0348, p0348, p0348] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2 row t.val u = true := by decide +kernel
end EP2P2W6

end
end Riesz10S3.CellCert.WindowPoly
