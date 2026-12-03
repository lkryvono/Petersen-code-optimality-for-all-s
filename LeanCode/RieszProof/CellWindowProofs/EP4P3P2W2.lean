import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3P2W2
import RieszProof.CellWindowChecks.G157
import RieszProof.CellWindowChecks.G158
import RieszProof.CellWindowChecks.G159
import RieszProof.CellWindowChecks.G160
import RieszProof.CellWindowChecks.G161

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3P2W2
def provedPayload (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1577_verified, p1579_verified, p1581_verified, p1583_verified, p1585_verified, p1587_verified, p1589_verified, p1591_verified, p1593_verified, p1595_verified, p1597_verified, p1599_verified, p1601_verified, p1601_verified, p1603_verified, p1605_verified, p1607_verified, p1609_verified, p1611_verified, p1601_verified] t else ![p1576_verified, p1578_verified, p1580_verified, p1582_verified, p1584_verified, p1586_verified, p1588_verified, p1590_verified, p1592_verified, p1594_verified, p1596_verified, p1598_verified, p1600_verified, p1600_verified, p1602_verified, p1604_verified, p1606_verified, p1608_verified, p1610_verified, p1600_verified] t

private theorem same (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
