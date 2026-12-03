import RieszProof.CellWindowData.G123

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3W2
def row : Window := (windows .EP3)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP3.cert.nt)) (u : Bool) : Payload := if u then ![p1231, p1233, p1235, p1235, p1235] t else ![p1230, p1232, p1234, p1234, p1234] t

theorem all_bound : ∀ (t : Fin (Cell.EP3.cert.nt)) (u : Bool),
    binds (payload t u) .EP3 row t.val u = true := by decide +kernel
end EP3W2

end
end Riesz10S3.CellCert.WindowPoly
