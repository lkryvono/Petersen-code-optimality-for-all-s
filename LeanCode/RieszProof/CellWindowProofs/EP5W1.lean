import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5W1
import RieszProof.CellWindowChecks.G166
import RieszProof.CellWindowChecks.G167
import RieszProof.CellWindowChecks.G168

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W1
def provedPayload (t : Fin Cell.EP5.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1663_verified, p1665_verified, p1667_verified, p1669_verified, p1671_verified, p1673_verified, p1675_verified, p1677_verified, p1679_verified, p1681_verified] t else ![p1662_verified, p1664_verified, p1666_verified, p1668_verified, p1670_verified, p1672_verified, p1674_verified, p1676_verified, p1678_verified, p1680_verified] t

private theorem same (t : Fin Cell.EP5.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5W1

end
end Riesz10S3.CellCert.WindowPoly
