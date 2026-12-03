import RieszProof.CellWindowData.G169
import RieszProof.CellWindowData.G170

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W3
def row : Window := (windows .EP5)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP5.cert.nt)) (u : Bool) : Payload := if u then ![p1697, p1697, p1699, p1699, p1701, p1701, p1701, p1701, p1701, p1701] t else ![p1696, p1696, p1698, p1698, p1700, p1700, p1700, p1700, p1700, p1700] t

theorem all_bound : ∀ (t : Fin (Cell.EP5.cert.nt)) (u : Bool),
    binds (payload t u) .EP5 row t.val u = true := by decide +kernel
end EP5W3

end
end Riesz10S3.CellCert.WindowPoly
