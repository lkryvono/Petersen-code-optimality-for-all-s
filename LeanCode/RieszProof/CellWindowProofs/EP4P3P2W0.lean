import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3P2W0
import RieszProof.CellWindowChecks.G150
import RieszProof.CellWindowChecks.G151
import RieszProof.CellWindowChecks.G152
import RieszProof.CellWindowChecks.G153

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3P2W0
def provedPayload (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1507_verified, p1509_verified, p1511_verified, p1511_verified, p1513_verified, p1515_verified, p1517_verified, p1519_verified, p1521_verified, p1523_verified, p1525_verified, p1527_verified, p1529_verified, p1529_verified, p1531_verified, p1533_verified, p1529_verified, p1535_verified, p1529_verified, p1529_verified] t else ![p1506_verified, p1508_verified, p1510_verified, p1510_verified, p1512_verified, p1514_verified, p1516_verified, p1518_verified, p1520_verified, p1522_verified, p1524_verified, p1526_verified, p1528_verified, p1528_verified, p1530_verified, p1532_verified, p1528_verified, p1534_verified, p1528_verified, p1528_verified] t

private theorem same (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3P2W0

end
end Riesz10S3.CellCert.WindowPoly
