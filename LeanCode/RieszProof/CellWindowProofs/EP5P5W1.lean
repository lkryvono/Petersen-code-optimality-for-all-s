import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P5W1
import RieszProof.CellWindowChecks.G170
import RieszProof.CellWindowChecks.G171

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P5W1
def provedPayload (t : Fin Cell.EP5P5.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1709_verified, p1709_verified, p1711_verified, p1711_verified, p1713_verified, p1713_verified, p1713_verified, p1713_verified, p1713_verified, p1713_verified, p1713_verified, p1713_verified] t else ![p1708_verified, p1708_verified, p1710_verified, p1710_verified, p1712_verified, p1712_verified, p1712_verified, p1712_verified, p1712_verified, p1712_verified, p1712_verified, p1712_verified] t

private theorem same (t : Fin Cell.EP5P5.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P5 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P5 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P5W1

end
end Riesz10S3.CellCert.WindowPoly
