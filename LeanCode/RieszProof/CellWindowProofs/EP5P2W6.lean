import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2W6
import RieszProof.CellWindowChecks.G018
import RieszProof.CellWindowChecks.G019
import RieszProof.CellWindowChecks.G020

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W6
def provedPayload (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0181_verified, p0183_verified, p0185_verified, p0187_verified, p0189_verified, p0191_verified, p0193_verified, p0193_verified, p0195_verified, p0197_verified, p0199_verified, p0201_verified, p0203_verified, p0193_verified, p0193_verified] t else ![p0180_verified, p0182_verified, p0184_verified, p0186_verified, p0188_verified, p0190_verified, p0192_verified, p0192_verified, p0194_verified, p0196_verified, p0198_verified, p0200_verified, p0202_verified, p0192_verified, p0192_verified] t

private theorem same (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2W6

end
end Riesz10S3.CellCert.WindowPoly
