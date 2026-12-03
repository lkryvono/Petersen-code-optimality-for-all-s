import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5W3
import RieszProof.CellWindowChecks.G169
import RieszProof.CellWindowChecks.G170

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W3
def provedPayload (t : Fin Cell.EP5.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1697_verified, p1697_verified, p1699_verified, p1699_verified, p1701_verified, p1701_verified, p1701_verified, p1701_verified, p1701_verified, p1701_verified] t else ![p1696_verified, p1696_verified, p1698_verified, p1698_verified, p1700_verified, p1700_verified, p1700_verified, p1700_verified, p1700_verified, p1700_verified] t

private theorem same (t : Fin Cell.EP5.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5W3

end
end Riesz10S3.CellCert.WindowPoly
