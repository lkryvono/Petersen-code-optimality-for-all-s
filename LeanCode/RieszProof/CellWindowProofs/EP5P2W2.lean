import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2W2
import RieszProof.CellWindowChecks.G006
import RieszProof.CellWindowChecks.G007
import RieszProof.CellWindowChecks.G008

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W2
def provedPayload (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0061_verified, p0063_verified, p0065_verified, p0067_verified, p0069_verified, p0071_verified, p0073_verified, p0075_verified, p0077_verified, p0079_verified, p0081_verified, p0083_verified, p0085_verified, p0087_verified, p0089_verified] t else ![p0060_verified, p0062_verified, p0064_verified, p0066_verified, p0068_verified, p0070_verified, p0072_verified, p0074_verified, p0076_verified, p0078_verified, p0080_verified, p0082_verified, p0084_verified, p0086_verified, p0088_verified] t

private theorem same (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2W2

end
end Riesz10S3.CellCert.WindowPoly
