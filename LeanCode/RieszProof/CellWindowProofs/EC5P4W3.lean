import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P4W3
import RieszProof.CellWindowChecks.G118
import RieszProof.CellWindowChecks.G119

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P4W3
def provedPayload (t : Fin Cell.EC5P4.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1189_verified, p1189_verified, p1189_verified, p1191_verified, p1191_verified, p1193_verified, p1193_verified, p1193_verified, p1193_verified, p1193_verified, p1193_verified] t else ![p1188_verified, p1188_verified, p1188_verified, p1190_verified, p1190_verified, p1192_verified, p1192_verified, p1192_verified, p1192_verified, p1192_verified, p1192_verified] t

private theorem same (t : Fin Cell.EC5P4.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P4 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P4 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P4W3

end
end Riesz10S3.CellCert.WindowPoly
