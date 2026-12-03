import RieszProof.CellWindowData.G150
import RieszProof.CellWindowData.G151
import RieszProof.CellWindowData.G152
import RieszProof.CellWindowData.G153

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3P2W0
def row : Window := (windows .EP4P3P2)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1507, p1509, p1511, p1511, p1513, p1515, p1517, p1519, p1521, p1523, p1525, p1527, p1529, p1529, p1531, p1533, p1529, p1535, p1529, p1529] t else ![p1506, p1508, p1510, p1510, p1512, p1514, p1516, p1518, p1520, p1522, p1524, p1526, p1528, p1528, p1530, p1532, p1528, p1534, p1528, p1528] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P3P2 row t.val u = true := by decide +kernel
end EP4P3P2W0

end
end Riesz10S3.CellCert.WindowPoly
