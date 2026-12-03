import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3W5
import RieszProof.CellWindowChecks.G093
import RieszProof.CellWindowChecks.G094

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W5
def provedPayload (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0939_verified, p0939_verified, p0939_verified, p0941_verified, p0941_verified, p0941_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified, p0943_verified] t else ![p0938_verified, p0938_verified, p0938_verified, p0940_verified, p0940_verified, p0940_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified, p0942_verified] t

private theorem same (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3W5

end
end Riesz10S3.CellCert.WindowPoly
