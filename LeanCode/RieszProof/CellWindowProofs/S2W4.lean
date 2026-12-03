import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.S2W4
import RieszProof.CellWindowChecks.G025

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace S2W4
def provedPayload (t : Fin Cell.S2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0253_verified, p0255_verified, p0257_verified] t else ![p0252_verified, p0254_verified, p0256_verified] t

private theorem same (t : Fin Cell.S2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .S2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .S2 row t u
  (by rw [same]; exact all_bound t u)⟩
end S2W4

end
end Riesz10S3.CellCert.WindowPoly
