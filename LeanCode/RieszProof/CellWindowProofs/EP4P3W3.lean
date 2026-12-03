import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3W3
import RieszProof.CellWindowChecks.G150

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3W3
def provedPayload (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1501_verified, p1501_verified, p1501_verified, p1503_verified, p1503_verified, p1505_verified, p1505_verified, p1505_verified, p1505_verified, p1505_verified, p1505_verified, p1505_verified, p1505_verified, p1505_verified, p1505_verified] t else ![p1500_verified, p1500_verified, p1500_verified, p1502_verified, p1502_verified, p1504_verified, p1504_verified, p1504_verified, p1504_verified, p1504_verified, p1504_verified, p1504_verified, p1504_verified, p1504_verified, p1504_verified] t

private theorem same (t : Fin Cell.EP4P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3W3

end
end Riesz10S3.CellCert.WindowPoly
