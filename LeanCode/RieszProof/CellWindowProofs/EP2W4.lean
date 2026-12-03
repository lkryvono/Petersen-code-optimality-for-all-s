import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP2W4
import RieszProof.CellWindowChecks.G028

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP2W4
def provedPayload (t : Fin Cell.EP2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0283_verified, p0285_verified, p0287_verified] t else ![p0282_verified, p0284_verified, p0286_verified] t

private theorem same (t : Fin Cell.EP2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP2W4

end
end Riesz10S3.CellCert.WindowPoly
