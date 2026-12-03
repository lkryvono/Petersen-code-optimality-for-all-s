import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.XW0
import RieszProof.CellWindowChecks.G175

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace XW0
def provedPayload (t : Fin Cell.X.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1751_verified, p1751_verified, p1751_verified, p1753_verified, p1753_verified, p1753_verified, p1755_verified, p1757_verified, p1757_verified, p1757_verified, p1757_verified, p1757_verified] t else ![p1750_verified, p1750_verified, p1750_verified, p1752_verified, p1752_verified, p1752_verified, p1754_verified, p1756_verified, p1756_verified, p1756_verified, p1756_verified, p1756_verified] t

private theorem same (t : Fin Cell.X.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .X := ⟨row, fun t u => price_of_binding (provedPayload t u) .X row t u
  (by rw [same]; exact all_bound t u)⟩
end XW0

end
end Riesz10S3.CellCert.WindowPoly
