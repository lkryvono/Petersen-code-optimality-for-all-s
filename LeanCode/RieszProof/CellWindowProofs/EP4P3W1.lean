import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3W1
import RieszProof.CellWindowChecks.G144
import RieszProof.CellWindowChecks.G145
import RieszProof.CellWindowChecks.G146

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W1
def provedPayload (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1441_verified, p1443_verified, p1445_verified, p1447_verified, p1449_verified, p1451_verified, p1453_verified, p1455_verified, p1457_verified, p1459_verified, p1461_verified, p1463_verified, p1465_verified, p1467_verified, p1469_verified] t else ![p1440_verified, p1442_verified, p1444_verified, p1446_verified, p1448_verified, p1450_verified, p1452_verified, p1454_verified, p1456_verified, p1458_verified, p1460_verified, p1462_verified, p1464_verified, p1466_verified, p1468_verified] t

private theorem same (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3W1

end
end Riesz10S3.CellCert.WindowPoly
