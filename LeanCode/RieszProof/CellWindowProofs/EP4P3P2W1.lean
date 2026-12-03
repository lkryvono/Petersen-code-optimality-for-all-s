import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3P2W1
import RieszProof.CellWindowChecks.G153
import RieszProof.CellWindowChecks.G154
import RieszProof.CellWindowChecks.G155
import RieszProof.CellWindowChecks.G156
import RieszProof.CellWindowChecks.G157

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3P2W1
def provedPayload (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1537_verified, p1539_verified, p1541_verified, p1543_verified, p1545_verified, p1547_verified, p1549_verified, p1551_verified, p1553_verified, p1555_verified, p1557_verified, p1559_verified, p1561_verified, p1563_verified, p1565_verified, p1567_verified, p1569_verified, p1571_verified, p1573_verified, p1575_verified] t else ![p1536_verified, p1538_verified, p1540_verified, p1542_verified, p1544_verified, p1546_verified, p1548_verified, p1550_verified, p1552_verified, p1554_verified, p1556_verified, p1558_verified, p1560_verified, p1562_verified, p1564_verified, p1566_verified, p1568_verified, p1570_verified, p1572_verified, p1574_verified] t

private theorem same (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3P2W1

end
end Riesz10S3.CellCert.WindowPoly
