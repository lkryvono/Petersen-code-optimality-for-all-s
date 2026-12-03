import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2W5
import RieszProof.CellWindowChecks.G015
import RieszProof.CellWindowChecks.G016
import RieszProof.CellWindowChecks.G017

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W5
def provedPayload (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0151_verified, p0153_verified, p0155_verified, p0157_verified, p0159_verified, p0161_verified, p0163_verified, p0165_verified, p0167_verified, p0169_verified, p0171_verified, p0173_verified, p0175_verified, p0177_verified, p0179_verified] t else ![p0150_verified, p0152_verified, p0154_verified, p0156_verified, p0158_verified, p0160_verified, p0162_verified, p0164_verified, p0166_verified, p0168_verified, p0170_verified, p0172_verified, p0174_verified, p0176_verified, p0178_verified] t

private theorem same (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2W5

end
end Riesz10S3.CellCert.WindowPoly
