import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5W0
import RieszProof.CellWindowChecks.G164
import RieszProof.CellWindowChecks.G165
import RieszProof.CellWindowChecks.G166

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5W0
def provedPayload (t : Fin Cell.EP5.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1643_verified, p1645_verified, p1647_verified, p1649_verified, p1651_verified, p1653_verified, p1655_verified, p1657_verified, p1659_verified, p1661_verified] t else ![p1642_verified, p1644_verified, p1646_verified, p1648_verified, p1650_verified, p1652_verified, p1654_verified, p1656_verified, p1658_verified, p1660_verified] t

private theorem same (t : Fin Cell.EP5.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5W0

end
end Riesz10S3.CellCert.WindowPoly
