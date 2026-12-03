import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3P2W3
import RieszProof.CellWindowChecks.G106

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W3
def provedPayload (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1065_verified, p1065_verified, p1065_verified, p1065_verified, p1067_verified, p1067_verified, p1067_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified, p1069_verified] t else ![p1064_verified, p1064_verified, p1064_verified, p1064_verified, p1066_verified, p1066_verified, p1066_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified, p1068_verified] t

private theorem same (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3P2W3

end
end Riesz10S3.CellCert.WindowPoly
