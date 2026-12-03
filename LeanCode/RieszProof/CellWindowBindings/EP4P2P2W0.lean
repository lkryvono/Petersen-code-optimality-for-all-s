import RieszProof.CellWindowData.G136

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2W0
def row : Window := (windows .EP4P2P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P2P2.cert.nt)) (u : Bool) : Payload := if u then ![p1363, p1363, p1363, p1365, p1367, p1367, p1367, p1367, p1367, p1367, p1367, p1367] t else ![p1362, p1362, p1362, p1364, p1366, p1366, p1366, p1366, p1366, p1366, p1366, p1366] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P2P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P2P2 row t.val u = true := by decide +kernel
end EP4P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
