import RieszProof.CellWindowData.G027

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2W2
def row : Window := (windows .EP2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP2.cert.nt)) (u : Bool) : Payload := if u then ![p0271, p0273, p0275] t else ![p0270, p0272, p0274] t

theorem all_bound : ∀ (t : Fin (Cell.EP2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2 row t.val u = true := by decide +kernel
end EP2W2

end
end Riesz10S3.CellCert.WindowPoly
