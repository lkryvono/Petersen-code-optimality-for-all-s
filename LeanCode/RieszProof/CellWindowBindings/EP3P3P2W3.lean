import RieszProof.CellWindowData.G133

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2W3
def row : Window := (windows .EP3P3P2)[3]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1333, p1333, p1335, p1337, p1337, p1337, p1337, p1337, p1337, p1337, p1337, p1337] t else ![p1332, p1332, p1334, p1336, p1336, p1336, p1336, p1336, p1336, p1336, p1336, p1336] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2 row t.val u = true := by decide +kernel
end EP3P3P2W3

end
end Riesz10S3.CellCert.WindowPoly
