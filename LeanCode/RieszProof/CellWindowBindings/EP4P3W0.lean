import RieszProof.CellWindowData.G141
import RieszProof.CellWindowData.G142
import RieszProof.CellWindowData.G143

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W0
def row : Window := (windows .EP4P3)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool) : Payload := if u then ![p1411, p1413, p1415, p1417, p1419, p1421, p1423, p1425, p1427, p1429, p1431, p1433, p1435, p1437, p1439] t else ![p1410, p1412, p1414, p1416, p1418, p1420, p1422, p1424, p1426, p1428, p1430, p1432, p1434, p1436, p1438] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P3 row t.val u = true := by decide +kernel
end EP4P3W0

end
end Riesz10S3.CellCert.WindowPoly
