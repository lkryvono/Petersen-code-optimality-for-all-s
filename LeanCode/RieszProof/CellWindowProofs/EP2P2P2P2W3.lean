import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2P2P2P2W3
import RieszProof.CellWindowChecks.G040
import RieszProof.CellWindowChecks.G041

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2P2P2W3
def provedPayload (t : Fin Cell.EP2P2P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0407_verified, p0409_verified, p0411_verified, p0413_verified] t else ![p0406_verified, p0408_verified, p0410_verified, p0412_verified] t

private theorem same (t : Fin Cell.EP2P2P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2P2P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2P2P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2P2P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
