import RieszProof.CellWindowData.G124

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2W0
def row : Window := (windows .EP3P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1243, p1243, p1245, p1247, p1247, p1247, p1247, p1247, p1247] t else ![p1242, p1242, p1244, p1246, p1246, p1246, p1246, p1246, p1246] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2 row t.val u = true := by decide +kernel
end EP3P2W0

end
end Riesz10S3.CellCert.WindowPoly
