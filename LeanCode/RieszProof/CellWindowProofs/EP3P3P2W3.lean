import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P3P2W3
import RieszProof.CellWindowChecks.G133

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2W3
def provedPayload (t : Fin Cell.EP3P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1333_verified, p1333_verified, p1335_verified, p1337_verified, p1337_verified, p1337_verified, p1337_verified, p1337_verified, p1337_verified, p1337_verified, p1337_verified, p1337_verified] t else ![p1332_verified, p1332_verified, p1334_verified, p1336_verified, p1336_verified, p1336_verified, p1336_verified, p1336_verified, p1336_verified, p1336_verified, p1336_verified, p1336_verified] t

private theorem same (t : Fin Cell.EP3P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P3P2W3

end
end Riesz10S3.CellCert.WindowPoly
