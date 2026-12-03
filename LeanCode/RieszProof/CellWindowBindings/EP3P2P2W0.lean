import RieszProof.CellWindowData.G020

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2W0
def row : Window := (windows .EP3P2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0205, p0205, p0207, p0209, p0209, p0209, p0209, p0209, p0209, p0209] t else ![p0204, p0204, p0206, p0208, p0208, p0208, p0208, p0208, p0208, p0208] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2P2 row t.val u = true := by decide +kernel
end EP3P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
