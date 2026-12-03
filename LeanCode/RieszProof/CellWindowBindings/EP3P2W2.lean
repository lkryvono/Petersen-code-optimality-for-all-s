import RieszProof.CellWindowData.G125

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2W2
def row : Window := (windows .EP3P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1255, p1255, p1257, p1259, p1259, p1259, p1259, p1259, p1259] t else ![p1254, p1254, p1256, p1258, p1258, p1258, p1258, p1258, p1258] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P2 row t.val u = true := by decide +kernel
end EP3P2W2

end
end Riesz10S3.CellCert.WindowPoly
