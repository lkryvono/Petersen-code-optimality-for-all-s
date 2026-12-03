import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P2W0
import RieszProof.CellWindowChecks.G133
import RieszProof.CellWindowChecks.G134

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2W0
def provedPayload (t : Fin Cell.EP4P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1339_verified, p1339_verified, p1339_verified, p1341_verified, p1343_verified, p1343_verified, p1343_verified, p1343_verified, p1343_verified, p1343_verified, p1343_verified] t else ![p1338_verified, p1338_verified, p1338_verified, p1340_verified, p1342_verified, p1342_verified, p1342_verified, p1342_verified, p1342_verified, p1342_verified, p1342_verified] t

private theorem same (t : Fin Cell.EP4P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P2W0

end
end Riesz10S3.CellCert.WindowPoly
