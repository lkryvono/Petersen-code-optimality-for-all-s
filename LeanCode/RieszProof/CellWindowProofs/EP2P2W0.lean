import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2P2W0
import RieszProof.CellWindowChecks.G029
import RieszProof.CellWindowChecks.G030

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W0
def provedPayload (t : Fin Cell.EP2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0299_verified, p0301_verified, p0303_verified, p0305_verified] t else ![p0298_verified, p0300_verified, p0302_verified, p0304_verified] t

private theorem same (t : Fin Cell.EP2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2P2W0

end
end Riesz10S3.CellCert.WindowPoly
