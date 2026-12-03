import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2P2W2
import RieszProof.CellWindowChecks.G031
import RieszProof.CellWindowChecks.G032

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W2
def provedPayload (t : Fin Cell.EP2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0315_verified, p0317_verified, p0319_verified, p0321_verified] t else ![p0314_verified, p0316_verified, p0318_verified, p0320_verified] t

private theorem same (t : Fin Cell.EP2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2P2W2

end
end Riesz10S3.CellCert.WindowPoly
