import RieszProof.CellWindowData.G022

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2W3
def row : Window := (windows .EP3P2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0223, p0223, p0225, p0227, p0227, p0227, p0227, p0227, p0227, p0227] t else ![p0222, p0222, p0224, p0226, p0226, p0226, p0226, p0226, p0226, p0226] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2P2 row t.val u = true := by decide +kernel
end EP3P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
