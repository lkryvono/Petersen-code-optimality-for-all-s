import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P2P2W1
import RieszProof.CellWindowChecks.G021

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P2P2W1
def provedPayload (t : Fin Cell.EP3P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0211_verified, p0211_verified, p0213_verified, p0215_verified, p0215_verified, p0215_verified, p0215_verified, p0215_verified, p0215_verified, p0215_verified] t else ![p0210_verified, p0210_verified, p0212_verified, p0214_verified, p0214_verified, p0214_verified, p0214_verified, p0214_verified, p0214_verified, p0214_verified] t

private theorem same (t : Fin Cell.EP3P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
