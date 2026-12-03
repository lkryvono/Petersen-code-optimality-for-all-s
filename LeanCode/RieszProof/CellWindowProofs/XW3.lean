import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.XW3
import RieszProof.CellWindowChecks.G177
import RieszProof.CellWindowChecks.G178

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace XW3
def provedPayload (t : Fin Cell.X.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1775_verified, p1775_verified, p1775_verified, p1777_verified, p1777_verified, p1777_verified, p1779_verified, p1781_verified, p1781_verified, p1781_verified, p1781_verified, p1781_verified] t else ![p1774_verified, p1774_verified, p1774_verified, p1776_verified, p1776_verified, p1776_verified, p1778_verified, p1780_verified, p1780_verified, p1780_verified, p1780_verified, p1780_verified] t

private theorem same (t : Fin Cell.X.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .X := ⟨row, fun t u => price_of_binding (provedPayload t u) .X row t u
  (by rw [same]; exact all_bound t u)⟩
end XW3

end
end Riesz10S3.CellCert.WindowPoly
