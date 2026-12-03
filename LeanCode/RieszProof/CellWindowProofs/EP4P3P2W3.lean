import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P3P2W3
import RieszProof.CellWindowChecks.G161

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P3P2W3
def provedPayload (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1613_verified, p1613_verified, p1613_verified, p1613_verified, p1615_verified, p1615_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified, p1617_verified] t else ![p1612_verified, p1612_verified, p1612_verified, p1612_verified, p1614_verified, p1614_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified, p1616_verified] t

private theorem same (t : Fin Cell.EP4P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P3P2W3

end
end Riesz10S3.CellCert.WindowPoly
