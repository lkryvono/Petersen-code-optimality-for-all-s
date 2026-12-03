import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2P2W5
import RieszProof.CellWindowChecks.G033
import RieszProof.CellWindowChecks.G034

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2W5
def provedPayload (t : Fin Cell.EP2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0339_verified, p0341_verified, p0343_verified, p0345_verified] t else ![p0338_verified, p0340_verified, p0342_verified, p0344_verified] t

private theorem same (t : Fin Cell.EP2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2P2W5

end
end Riesz10S3.CellCert.WindowPoly
