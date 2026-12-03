import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP7W2
import RieszProof.CellWindowChecks.G173
import RieszProof.CellWindowChecks.G174

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W2
def provedPayload (t : Fin Cell.EP7.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1739_verified, p1739_verified, p1739_verified, p1741_verified, p1741_verified, p1741_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified, p1743_verified] t else ![p1738_verified, p1738_verified, p1738_verified, p1740_verified, p1740_verified, p1740_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified, p1742_verified] t

private theorem same (t : Fin Cell.EP7.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP7 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP7 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP7W2

end
end Riesz10S3.CellCert.WindowPoly
