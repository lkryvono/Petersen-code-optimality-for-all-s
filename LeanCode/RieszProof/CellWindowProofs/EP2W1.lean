import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2W1
import RieszProof.CellWindowChecks.G026

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2W1
def provedPayload (t : Fin Cell.EP2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0265_verified, p0267_verified, p0269_verified] t else ![p0264_verified, p0266_verified, p0268_verified] t

private theorem same (t : Fin Cell.EP2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2W1

end
end Riesz10S3.CellCert.WindowPoly
