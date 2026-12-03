import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P3P2P2W4
import RieszProof.CellWindowChecks.G048
import RieszProof.CellWindowChecks.G049

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W4
def provedPayload (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0487_verified, p0487_verified, p0489_verified, p0491_verified, p0491_verified, p0491_verified, p0491_verified, p0491_verified, p0491_verified] t else ![p0486_verified, p0486_verified, p0488_verified, p0490_verified, p0490_verified, p0490_verified, p0490_verified, p0490_verified, p0490_verified] t

private theorem same (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P3P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P3P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P3P2P2W4

end
end Riesz10S3.CellCert.WindowPoly
