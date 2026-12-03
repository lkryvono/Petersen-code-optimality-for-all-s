import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P3P2P2W0
import RieszProof.CellWindowChecks.G041
import RieszProof.CellWindowChecks.G042
import RieszProof.CellWindowChecks.G043

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W0
def provedPayload (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0415_verified, p0417_verified, p0419_verified, p0421_verified, p0423_verified, p0425_verified, p0427_verified, p0429_verified, p0431_verified] t else ![p0414_verified, p0416_verified, p0418_verified, p0420_verified, p0422_verified, p0424_verified, p0426_verified, p0428_verified, p0430_verified] t

private theorem same (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P3P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P3P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P3P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
