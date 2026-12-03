import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2W3
import RieszProof.CellWindowChecks.G009
import RieszProof.CellWindowChecks.G010
import RieszProof.CellWindowChecks.G011

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W3
def provedPayload (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0091_verified, p0093_verified, p0095_verified, p0097_verified, p0099_verified, p0101_verified, p0103_verified, p0105_verified, p0107_verified, p0109_verified, p0111_verified, p0113_verified, p0115_verified, p0117_verified, p0119_verified] t else ![p0090_verified, p0092_verified, p0094_verified, p0096_verified, p0098_verified, p0100_verified, p0102_verified, p0104_verified, p0106_verified, p0108_verified, p0110_verified, p0112_verified, p0114_verified, p0116_verified, p0118_verified] t

private theorem same (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2W3

end
end Riesz10S3.CellCert.WindowPoly
