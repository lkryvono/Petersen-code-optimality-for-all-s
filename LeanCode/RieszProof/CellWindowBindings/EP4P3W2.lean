import RieszProof.CellWindowData.G147
import RieszProof.CellWindowData.G148
import RieszProof.CellWindowData.G149

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W2
def row : Window := (windows .EP4P3)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool) : Payload := if u then ![p1471, p1473, p1475, p1477, p1479, p1481, p1483, p1485, p1487, p1489, p1491, p1493, p1495, p1497, p1499] t else ![p1470, p1472, p1474, p1476, p1478, p1480, p1482, p1484, p1486, p1488, p1490, p1492, p1494, p1496, p1498] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P3 row t.val u = true := by decide +kernel
end EP4P3W2

end
end Riesz10S3.CellCert.WindowPoly
