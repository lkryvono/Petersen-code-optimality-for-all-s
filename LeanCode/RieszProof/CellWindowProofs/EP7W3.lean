import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP7W3
import RieszProof.CellWindowChecks.G174

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W3
def provedPayload (t : Fin Cell.EP7.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1745_verified, p1745_verified, p1745_verified, p1747_verified, p1747_verified, p1747_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified, p1749_verified] t else ![p1744_verified, p1744_verified, p1744_verified, p1746_verified, p1746_verified, p1746_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified, p1748_verified] t

private theorem same (t : Fin Cell.EP7.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP7 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP7 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP7W3

end
end Riesz10S3.CellCert.WindowPoly
