import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P2W2
import RieszProof.CellWindowChecks.G108

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2W2
def provedPayload (t : Fin Cell.EC5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1083_verified, p1083_verified, p1085_verified, p1087_verified, p1087_verified, p1087_verified, p1087_verified] t else ![p1082_verified, p1082_verified, p1084_verified, p1086_verified, p1086_verified, p1086_verified, p1086_verified] t

private theorem same (t : Fin Cell.EC5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P2W2

end
end Riesz10S3.CellCert.WindowPoly
