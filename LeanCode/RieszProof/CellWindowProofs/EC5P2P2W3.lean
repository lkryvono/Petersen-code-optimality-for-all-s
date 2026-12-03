import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P2P2W3
import RieszProof.CellWindowChecks.G111

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P2P2W3
def provedPayload (t : Fin Cell.EC5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1113_verified, p1113_verified, p1115_verified, p1117_verified, p1117_verified, p1117_verified, p1117_verified] t else ![p1112_verified, p1112_verified, p1114_verified, p1116_verified, p1116_verified, p1116_verified, p1116_verified] t

private theorem same (t : Fin Cell.EC5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
