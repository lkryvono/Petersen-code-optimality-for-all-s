import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P2W0
import RieszProof.CellWindowChecks.G107

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2W0
def provedPayload (t : Fin Cell.EC5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1071_verified, p1071_verified, p1073_verified, p1075_verified, p1075_verified, p1075_verified, p1075_verified] t else ![p1070_verified, p1070_verified, p1072_verified, p1074_verified, p1074_verified, p1074_verified, p1074_verified] t

private theorem same (t : Fin Cell.EC5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P2W0

end
end Riesz10S3.CellCert.WindowPoly
