import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P3P2W2
import RieszProof.CellWindowChecks.G132
import RieszProof.CellWindowChecks.G133

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2W2
def provedPayload (t : Fin Cell.EP3P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1327_verified, p1327_verified, p1329_verified, p1331_verified, p1331_verified, p1331_verified, p1331_verified, p1331_verified, p1331_verified, p1331_verified, p1331_verified, p1331_verified] t else ![p1326_verified, p1326_verified, p1328_verified, p1330_verified, p1330_verified, p1330_verified, p1330_verified, p1330_verified, p1330_verified, p1330_verified, p1330_verified, p1330_verified] t

private theorem same (t : Fin Cell.EP3P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
