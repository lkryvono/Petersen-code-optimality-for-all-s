import RieszProof.CellWindowData.G124
import RieszProof.CellWindowData.G125

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2W1
def row : Window := (windows .EP3P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1249, p1249, p1251, p1253, p1253, p1253, p1253, p1253, p1253] t else ![p1248, p1248, p1250, p1252, p1252, p1252, p1252, p1252, p1252] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2 row t.val u = true := by decide +kernel
end EP3P2W1

end
end Riesz10S3.CellCert.WindowPoly
