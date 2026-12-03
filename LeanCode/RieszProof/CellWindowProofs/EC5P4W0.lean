import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P4W0
import RieszProof.CellWindowChecks.G117

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P4W0
def provedPayload (t : Fin Cell.EC5P4.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1171_verified, p1171_verified, p1171_verified, p1173_verified, p1173_verified, p1175_verified, p1175_verified, p1175_verified, p1175_verified, p1175_verified, p1175_verified] t else ![p1170_verified, p1170_verified, p1170_verified, p1172_verified, p1172_verified, p1174_verified, p1174_verified, p1174_verified, p1174_verified, p1174_verified, p1174_verified] t

private theorem same (t : Fin Cell.EC5P4.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P4 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P4 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P4W0

end
end Riesz10S3.CellCert.WindowPoly
