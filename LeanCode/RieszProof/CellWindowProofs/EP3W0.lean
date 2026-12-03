import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3W0
import RieszProof.CellWindowChecks.G121
import RieszProof.CellWindowChecks.G122

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3W0
def provedPayload (t : Fin Cell.EP3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1219_verified, p1221_verified, p1223_verified, p1223_verified, p1223_verified] t else ![p1218_verified, p1220_verified, p1222_verified, p1222_verified, p1222_verified] t

private theorem same (t : Fin Cell.EP3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3W0

end
end Riesz10S3.CellCert.WindowPoly
