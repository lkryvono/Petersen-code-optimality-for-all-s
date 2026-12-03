import RieszProof.CellWindowData.G026

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2W1
def row : Window := (windows .EP2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP2.cert.nt)) (u : Bool) : Payload := if u then ![p0265, p0267, p0269] t else ![p0264, p0266, p0268] t

theorem all_bound : ∀ (t : Fin (Cell.EP2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2 row t.val u = true := by decide +kernel
end EP2W1

end
end Riesz10S3.CellCert.WindowPoly
