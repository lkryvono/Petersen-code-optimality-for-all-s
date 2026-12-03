import RieszProof.CellWindowData.G132

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2W1
def row : Window := (windows .EP3P3P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1321, p1321, p1323, p1325, p1325, p1325, p1325, p1325, p1325, p1325, p1325, p1325] t else ![p1320, p1320, p1322, p1324, p1324, p1324, p1324, p1324, p1324, p1324, p1324, p1324] t

theorem all_bound : ∀ (t : Fin (Cell.EP3P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP3P3P2 row t.val u = true := by decide +kernel
end EP3P3P2W1

end
end Riesz10S3.CellCert.WindowPoly
