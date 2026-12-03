import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2P2P2W3
import RieszProof.CellWindowChecks.G037
import RieszProof.CellWindowChecks.G038

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2P2P2W3
def provedPayload (t : Fin Cell.EP2P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0375_verified, p0377_verified, p0379_verified, p0381_verified] t else ![p0374_verified, p0376_verified, p0378_verified, p0380_verified] t

private theorem same (t : Fin Cell.EP2P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
