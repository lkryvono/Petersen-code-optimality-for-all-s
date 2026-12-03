import RieszProof.CellWindowData.G131

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2W0
def row : Window := (windows .EP3P3P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1315, p1315, p1317, p1319, p1319, p1319, p1319, p1319, p1319, p1319, p1319, p1319] t else ![p1314, p1314, p1316, p1318, p1318, p1318, p1318, p1318, p1318, p1318, p1318, p1318] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2 row t.val u = true := by decide +kernel
end EP3P3P2W0

end
end Riesz10S3.CellCert.WindowPoly
