import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.XW2
import RieszProof.CellWindowChecks.G176
import RieszProof.CellWindowChecks.G177

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace XW2
def provedPayload (t : Fin Cell.X.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1767_verified, p1767_verified, p1767_verified, p1769_verified, p1769_verified, p1769_verified, p1771_verified, p1773_verified, p1773_verified, p1773_verified, p1773_verified, p1773_verified] t else ![p1766_verified, p1766_verified, p1766_verified, p1768_verified, p1768_verified, p1768_verified, p1770_verified, p1772_verified, p1772_verified, p1772_verified, p1772_verified, p1772_verified] t

private theorem same (t : Fin Cell.X.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .X := ⟨row, fun t u => price_of_binding (provedPayload t u) .X row t u
  (by rw [same]; exact all_bound t u)⟩
end XW2

end
end Riesz10S3.CellCert.WindowPoly
