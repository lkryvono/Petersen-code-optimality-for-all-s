import RieszProof.CellWindowData.G032

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W3
def row : Window := (windows .EP2P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool) : Payload := if u then ![p0323, p0325, p0327, p0329] t else ![p0322, p0324, p0326, p0328] t

theorem all_bound : ∀ (t : Fin (Cell.EP2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2P2 row t.val u = true := by decide +kernel
end EP2P2W3

end
end Riesz10S3.CellCert.WindowPoly
