import RieszProof.CellWindowData.G126

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2W3
def row : Window := (windows .EP3P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1261, p1261, p1263, p1265, p1265, p1265, p1265, p1265, p1265] t else ![p1260, p1260, p1262, p1264, p1264, p1264, p1264, p1264, p1264] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2 row t.val u = true := by decide +kernel
end EP3P2W3

end
end Riesz10S3.CellCert.WindowPoly
