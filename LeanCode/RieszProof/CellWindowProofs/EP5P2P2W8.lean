import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W8
import RieszProof.CellWindowChecks.G073

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W8
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0733_verified, p0733_verified, p0733_verified, p0735_verified, p0735_verified, p0737_verified, p0737_verified, p0737_verified, p0737_verified, p0737_verified, p0737_verified, p0737_verified, p0737_verified, p0737_verified, p0737_verified] t else ![p0732_verified, p0732_verified, p0732_verified, p0734_verified, p0734_verified, p0736_verified, p0736_verified, p0736_verified, p0736_verified, p0736_verified, p0736_verified, p0736_verified, p0736_verified, p0736_verified, p0736_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W8

end
end Riesz10S3.CellCert.WindowPoly
