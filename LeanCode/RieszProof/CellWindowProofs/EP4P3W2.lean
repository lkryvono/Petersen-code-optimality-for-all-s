import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3W2
import RieszProof.CellWindowChecks.G147
import RieszProof.CellWindowChecks.G148
import RieszProof.CellWindowChecks.G149

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W2
def provedPayload (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1471_verified, p1473_verified, p1475_verified, p1477_verified, p1479_verified, p1481_verified, p1483_verified, p1485_verified, p1487_verified, p1489_verified, p1491_verified, p1493_verified, p1495_verified, p1497_verified, p1499_verified] t else ![p1470_verified, p1472_verified, p1474_verified, p1476_verified, p1478_verified, p1480_verified, p1482_verified, p1484_verified, p1486_verified, p1488_verified, p1490_verified, p1492_verified, p1494_verified, p1496_verified, p1498_verified] t

private theorem same (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3W2

end
end Riesz10S3.CellCert.WindowPoly
