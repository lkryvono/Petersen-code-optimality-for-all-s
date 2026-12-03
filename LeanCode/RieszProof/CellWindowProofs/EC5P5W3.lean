import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P5W3
import RieszProof.CellWindowChecks.G121

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P5W3
def provedPayload (t : Fin Cell.EC5P5.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1213_verified, p1213_verified, p1213_verified, p1215_verified, p1215_verified, p1215_verified, p1217_verified, p1217_verified, p1217_verified, p1217_verified, p1217_verified] t else ![p1212_verified, p1212_verified, p1212_verified, p1214_verified, p1214_verified, p1214_verified, p1216_verified, p1216_verified, p1216_verified, p1216_verified, p1216_verified] t

private theorem same (t : Fin Cell.EC5P5.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P5 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P5 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P5W3

end
end Riesz10S3.CellCert.WindowPoly
