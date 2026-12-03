import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2P2P2W2
import RieszProof.CellWindowChecks.G036
import RieszProof.CellWindowChecks.G037

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2P2W2
def provedPayload (t : Fin Cell.EP2P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0367_verified, p0369_verified, p0371_verified, p0373_verified] t else ![p0366_verified, p0368_verified, p0370_verified, p0372_verified] t

private theorem same (t : Fin Cell.EP2P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
