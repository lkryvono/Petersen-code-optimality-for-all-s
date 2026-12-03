import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP7W0
import RieszProof.CellWindowChecks.G172
import RieszProof.CellWindowChecks.G173

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W0
def provedPayload (t : Fin Cell.EP7.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1727_verified, p1727_verified, p1727_verified, p1729_verified, p1729_verified, p1729_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified, p1731_verified] t else ![p1726_verified, p1726_verified, p1726_verified, p1728_verified, p1728_verified, p1728_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified, p1730_verified] t

private theorem same (t : Fin Cell.EP7.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP7 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP7 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP7W0

end
end Riesz10S3.CellCert.WindowPoly
