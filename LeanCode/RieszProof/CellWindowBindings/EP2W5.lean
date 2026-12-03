import RieszProof.CellWindowData.G028
import RieszProof.CellWindowData.G029

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2W5
def row : Window := (windows .EP2)[5]'(by decide +kernel)
def payload (t : Fin (Cell.EP2.cert.nt)) (u : Bool) : Payload := if u then ![p0289, p0291, p0293] t else ![p0288, p0290, p0292] t

theorem all_bound : ∀ (t : Fin (Cell.EP2.cert.nt)) (u : Bool),
    binds (payload t u) .EP2 row t.val u = true := by decide +kernel
end EP2W5

end
end Riesz10S3.CellCert.WindowPoly
