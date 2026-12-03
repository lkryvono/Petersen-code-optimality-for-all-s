import RieszProof.CellWindowData.G153
import RieszProof.CellWindowData.G154
import RieszProof.CellWindowData.G155
import RieszProof.CellWindowData.G156
import RieszProof.CellWindowData.G157

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3P2W1
def row : Window := (windows .EP4P3P2)[1]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1537, p1539, p1541, p1543, p1545, p1547, p1549, p1551, p1553, p1555, p1557, p1559, p1561, p1563, p1565, p1567, p1569, p1571, p1573, p1575] t else ![p1536, p1538, p1540, p1542, p1544, p1546, p1548, p1550, p1552, p1554, p1556, p1558, p1560, p1562, p1564, p1566, p1568, p1570, p1572, p1574] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P3P2 row t.val u = true := by decide +kernel
end EP4P3P2W1

end
end Riesz10S3.CellCert.WindowPoly
