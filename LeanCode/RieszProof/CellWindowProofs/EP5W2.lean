import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5W2
import RieszProof.CellWindowChecks.G168
import RieszProof.CellWindowChecks.G169

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W2
def provedPayload (t : Fin Cell.EP5.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1683_verified, p1685_verified, p1687_verified, p1689_verified, p1691_verified, p1693_verified, p1695_verified, p1693_verified, p1693_verified, p1693_verified] t else ![p1682_verified, p1684_verified, p1686_verified, p1688_verified, p1690_verified, p1692_verified, p1694_verified, p1692_verified, p1692_verified, p1692_verified] t

private theorem same (t : Fin Cell.EP5.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5W2

end
end Riesz10S3.CellCert.WindowPoly
