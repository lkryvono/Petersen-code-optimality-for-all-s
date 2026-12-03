import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.S2W0
import RieszProof.CellWindowChecks.G022
import RieszProof.CellWindowChecks.G023

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace S2W0
def provedPayload (t : Fin Cell.S2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0229_verified, p0231_verified, p0233_verified] t else ![p0228_verified, p0230_verified, p0232_verified] t

private theorem same (t : Fin Cell.S2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .S2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .S2 row t u
  (by rw [same]; exact all_bound t u)⟩
end S2W0

end
end Riesz10S3.CellCert.WindowPoly
