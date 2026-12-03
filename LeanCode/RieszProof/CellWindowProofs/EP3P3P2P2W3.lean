import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P3P2P2W3
import RieszProof.CellWindowChecks.G046
import RieszProof.CellWindowChecks.G047
import RieszProof.CellWindowChecks.G048

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W3
def provedPayload (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0469_verified, p0471_verified, p0473_verified, p0475_verified, p0477_verified, p0479_verified, p0481_verified, p0483_verified, p0485_verified] t else ![p0468_verified, p0470_verified, p0472_verified, p0474_verified, p0476_verified, p0478_verified, p0480_verified, p0482_verified, p0484_verified] t

private theorem same (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P3P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P3P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P3P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
