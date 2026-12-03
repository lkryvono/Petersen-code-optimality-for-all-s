import RieszProof.CellWindowData.G029

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2W6
def row : Window := (windows .EP2)[6]'(by decide +kernel)
def payload (t : Fin (Cell.EP2.cert.nt)) (u : Bool) : Payload := if u then ![p0295, p0297, p0297] t else ![p0294, p0296, p0296] t

theorem all_bound : ∀ (t : Fin (Cell.EP2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2 row t.val u = true := by decide +kernel
end EP2W6

end
end Riesz10S3.CellCert.WindowPoly
