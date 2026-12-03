import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P3P2W2
import RieszProof.CellWindowChecks.G115
import RieszProof.CellWindowChecks.G116

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P3P2W2
def provedPayload (t : Fin Cell.EC5P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1159_verified, p1159_verified, p1159_verified, p1161_verified, p1161_verified, p1163_verified, p1163_verified, p1163_verified, p1163_verified, p1163_verified] t else ![p1158_verified, p1158_verified, p1158_verified, p1160_verified, p1160_verified, p1162_verified, p1162_verified, p1162_verified, p1162_verified, p1162_verified] t

private theorem same (t : Fin Cell.EC5P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
