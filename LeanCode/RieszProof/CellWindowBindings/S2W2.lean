import RieszProof.CellWindowData.G024

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace S2W2
def row : Window := (windows .S2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.S2.cert.nt)) (u : Bool) : Payload := if u then ![p0241, p0243, p0245] t else ![p0240, p0242, p0244] t

theorem all_bound : ∀ (t : Fin (Cell.S2.cert.nt)) (u : Bool),
    binds (payload t u) .S2 row t.val u = true := by decide +kernel
end S2W2

end
end Riesz10S3.CellCert.WindowPoly
