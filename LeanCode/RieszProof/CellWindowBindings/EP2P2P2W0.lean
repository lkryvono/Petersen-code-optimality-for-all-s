import RieszProof.CellWindowData.G035

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2P2W0
def row : Window := (windows .EP2P2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0351, p0353, p0355, p0357] t else ![p0350, p0352, p0354, p0356] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2P2 row t.val u = true := by decide +kernel
end EP2P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
