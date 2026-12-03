import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P3W1
import RieszProof.CellWindowChecks.G129
import RieszProof.CellWindowChecks.G130

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3W1
def provedPayload (t : Fin Cell.EP3P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1297_verified, p1299_verified, p1301_verified, p1301_verified, p1301_verified, p1301_verified, p1301_verified, p1301_verified] t else ![p1296_verified, p1298_verified, p1300_verified, p1300_verified, p1300_verified, p1300_verified, p1300_verified, p1300_verified] t

private theorem same (t : Fin Cell.EP3P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P3W1

end
end Riesz10S3.CellCert.WindowPoly
