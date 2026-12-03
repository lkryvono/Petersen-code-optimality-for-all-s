import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P2W1
import RieszProof.CellWindowChecks.G124
import RieszProof.CellWindowChecks.G125

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2W1
def provedPayload (t : Fin Cell.EP3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1249_verified, p1249_verified, p1251_verified, p1253_verified, p1253_verified, p1253_verified, p1253_verified, p1253_verified, p1253_verified] t else ![p1248_verified, p1248_verified, p1250_verified, p1252_verified, p1252_verified, p1252_verified, p1252_verified, p1252_verified, p1252_verified] t

private theorem same (t : Fin Cell.EP3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P2W1

end
end Riesz10S3.CellCert.WindowPoly
