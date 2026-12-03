import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.S2W2
import RieszProof.CellWindowChecks.G024

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace S2W2
def provedPayload (t : Fin Cell.S2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0241_verified, p0243_verified, p0245_verified] t else ![p0240_verified, p0242_verified, p0244_verified] t

private theorem same (t : Fin Cell.S2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .S2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .S2 row t u
  (by rw [same]; exact all_bound t u)⟩
end S2W2

end
end Riesz10S3.CellCert.WindowPoly
