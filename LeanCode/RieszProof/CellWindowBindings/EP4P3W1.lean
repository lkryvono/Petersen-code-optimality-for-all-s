import RieszProof.CellWindowData.G144
import RieszProof.CellWindowData.G145
import RieszProof.CellWindowData.G146

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W1
def row : Window := (windows .EP4P3)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool) : Payload := if u then ![p1441, p1443, p1445, p1447, p1449, p1451, p1453, p1455, p1457, p1459, p1461, p1463, p1465, p1467, p1469] t else ![p1440, p1442, p1444, p1446, p1448, p1450, p1452, p1454, p1456, p1458, p1460, p1462, p1464, p1466, p1468] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P3 row t.val u = true := by decide +kernel
end EP4P3W1

end
end Riesz10S3.CellCert.WindowPoly
