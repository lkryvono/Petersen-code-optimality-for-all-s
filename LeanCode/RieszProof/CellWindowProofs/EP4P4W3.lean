import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P4W3
import RieszProof.CellWindowChecks.G163
import RieszProof.CellWindowChecks.G164

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P4W3
def provedPayload (t : Fin Cell.EP4P4.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1637_verified, p1637_verified, p1639_verified, p1641_verified, p1641_verified, p1641_verified, p1641_verified, p1641_verified, p1641_verified, p1641_verified] t else ![p1636_verified, p1636_verified, p1638_verified, p1640_verified, p1640_verified, p1640_verified, p1640_verified, p1640_verified, p1640_verified, p1640_verified] t

private theorem same (t : Fin Cell.EP4P4.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P4 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P4 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P4W3

end
end Riesz10S3.CellCert.WindowPoly
