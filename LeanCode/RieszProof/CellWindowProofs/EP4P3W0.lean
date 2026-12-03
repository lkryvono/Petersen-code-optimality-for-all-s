import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3W0
import RieszProof.CellWindowChecks.G141
import RieszProof.CellWindowChecks.G142
import RieszProof.CellWindowChecks.G143

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W0
def provedPayload (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1411_verified, p1413_verified, p1415_verified, p1417_verified, p1419_verified, p1421_verified, p1423_verified, p1425_verified, p1427_verified, p1429_verified, p1431_verified, p1433_verified, p1435_verified, p1437_verified, p1439_verified] t else ![p1410_verified, p1412_verified, p1414_verified, p1416_verified, p1418_verified, p1420_verified, p1422_verified, p1424_verified, p1426_verified, p1428_verified, p1430_verified, p1432_verified, p1434_verified, p1436_verified, p1438_verified] t

private theorem same (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3W0

end
end Riesz10S3.CellCert.WindowPoly
