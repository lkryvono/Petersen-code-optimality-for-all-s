import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP4P2P2P2W0
import RieszProof.CellWindowChecks.G138
import RieszProof.CellWindowChecks.G139

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP4P2P2P2W0
def provedPayload (t : Fin Cell.EP4P2P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1387_verified, p1387_verified, p1387_verified, p1389_verified, p1391_verified, p1391_verified, p1391_verified, p1391_verified] t else ![p1386_verified, p1386_verified, p1386_verified, p1388_verified, p1390_verified, p1390_verified, p1390_verified, p1390_verified] t

private theorem same (t : Fin Cell.EP4P2P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP4P2P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP4P2P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP4P2P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
