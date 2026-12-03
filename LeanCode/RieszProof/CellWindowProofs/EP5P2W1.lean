import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2W1
import RieszProof.CellWindowChecks.G003
import RieszProof.CellWindowChecks.G004
import RieszProof.CellWindowChecks.G005

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W1
def provedPayload (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0031_verified, p0033_verified, p0035_verified, p0037_verified, p0039_verified, p0041_verified, p0043_verified, p0045_verified, p0047_verified, p0049_verified, p0051_verified, p0053_verified, p0055_verified, p0057_verified, p0059_verified] t else ![p0030_verified, p0032_verified, p0034_verified, p0036_verified, p0038_verified, p0040_verified, p0042_verified, p0044_verified, p0046_verified, p0048_verified, p0050_verified, p0052_verified, p0054_verified, p0056_verified, p0058_verified] t

private theorem same (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2W1

end
end Riesz10S3.CellCert.WindowPoly
