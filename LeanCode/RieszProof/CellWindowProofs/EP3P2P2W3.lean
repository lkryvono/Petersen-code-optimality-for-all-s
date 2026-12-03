import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P2P2W3
import RieszProof.CellWindowChecks.G022

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2W3
def provedPayload (t : Fin Cell.EP3P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0223_verified, p0223_verified, p0225_verified, p0227_verified, p0227_verified, p0227_verified, p0227_verified, p0227_verified, p0227_verified, p0227_verified] t else ![p0222_verified, p0222_verified, p0224_verified, p0226_verified, p0226_verified, p0226_verified, p0226_verified, p0226_verified, p0226_verified, p0226_verified] t

private theorem same (t : Fin Cell.EP3P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
