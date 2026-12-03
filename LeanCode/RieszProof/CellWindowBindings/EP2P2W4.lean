import RieszProof.CellWindowData.G033

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W4
def row : Window := (windows .EP2P2)[4]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0331, p0333, p0335, p0337] t else ![p0330, p0332, p0334, p0336] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2 row t.val u = true := by decide +kernel
end EP2P2W4

end
end Riesz10S3.CellCert.WindowPoly
