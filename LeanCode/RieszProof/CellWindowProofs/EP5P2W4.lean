import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2W4
import RieszProof.CellWindowChecks.G012
import RieszProof.CellWindowChecks.G013
import RieszProof.CellWindowChecks.G014

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W4
def provedPayload (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0121_verified, p0123_verified, p0125_verified, p0127_verified, p0129_verified, p0131_verified, p0133_verified, p0135_verified, p0137_verified, p0139_verified, p0141_verified, p0143_verified, p0145_verified, p0147_verified, p0149_verified] t else ![p0120_verified, p0122_verified, p0124_verified, p0126_verified, p0128_verified, p0130_verified, p0132_verified, p0134_verified, p0136_verified, p0138_verified, p0140_verified, p0142_verified, p0144_verified, p0146_verified, p0148_verified] t

private theorem same (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2W4

end
end Riesz10S3.CellCert.WindowPoly
