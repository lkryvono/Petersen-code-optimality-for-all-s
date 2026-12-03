import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P2P2P2W3
import RieszProof.CellWindowChecks.G128

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2P2W3
def provedPayload (t : Fin Cell.EP3P2P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1285_verified, p1285_verified, p1287_verified, p1289_verified, p1289_verified, p1289_verified, p1289_verified, p1289_verified, p1289_verified] t else ![p1284_verified, p1284_verified, p1286_verified, p1288_verified, p1288_verified, p1288_verified, p1288_verified, p1288_verified, p1288_verified] t

private theorem same (t : Fin Cell.EP3P2P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P2P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P2P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P2P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
