import RieszProof.CellWindowData.G157
import RieszProof.CellWindowData.G158
import RieszProof.CellWindowData.G159
import RieszProof.CellWindowData.G160
import RieszProof.CellWindowData.G161

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3P2W2
def row : Window := (windows .EP4P3P2)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP4P3P2.cert.nt)) (u : Bool) : Payload := if u then ![p1577, p1579, p1581, p1583, p1585, p1587, p1589, p1591, p1593, p1595, p1597, p1599, p1601, p1601, p1603, p1605, p1607, p1609, p1611, p1601] t else ![p1576, p1578, p1580, p1582, p1584, p1586, p1588, p1590, p1592, p1594, p1596, p1598, p1600, p1600, p1602, p1604, p1606, p1608, p1610, p1600] t

theorem all_bound : ∀ (t : Fin (Cell.EP4P3P2.cert.nt)) (u : Bool),
    binds (payload t u) .EP4P3P2 row t.val u = true := by decide +kernel
end EP4P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
