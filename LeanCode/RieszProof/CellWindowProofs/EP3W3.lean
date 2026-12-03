import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3W3
import RieszProof.CellWindowChecks.G123
import RieszProof.CellWindowChecks.G124

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3W3
def provedPayload (t : Fin Cell.EP3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1237_verified, p1239_verified, p1241_verified, p1241_verified, p1241_verified] t else ![p1236_verified, p1238_verified, p1240_verified, p1240_verified, p1240_verified] t

private theorem same (t : Fin Cell.EP3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3W3

end
end Riesz10S3.CellCert.WindowPoly
