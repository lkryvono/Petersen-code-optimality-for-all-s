import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP7W1
import RieszProof.CellWindowChecks.G173

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP7W1
def provedPayload (t : Fin Cell.EP7.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1733_verified, p1733_verified, p1733_verified, p1735_verified, p1735_verified, p1735_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified, p1737_verified] t else ![p1732_verified, p1732_verified, p1732_verified, p1734_verified, p1734_verified, p1734_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified, p1736_verified] t

private theorem same (t : Fin Cell.EP7.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP7 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP7 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP7W1

end
end Riesz10S3.CellCert.WindowPoly
