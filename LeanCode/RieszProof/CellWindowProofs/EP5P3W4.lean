import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3W4
import RieszProof.CellWindowChecks.G089
import RieszProof.CellWindowChecks.G090
import RieszProof.CellWindowChecks.G091
import RieszProof.CellWindowChecks.G092
import RieszProof.CellWindowChecks.G093

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W4
def provedPayload (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0899_verified, p0901_verified, p0903_verified, p0905_verified, p0907_verified, p0909_verified, p0911_verified, p0913_verified, p0915_verified, p0917_verified, p0919_verified, p0921_verified, p0923_verified, p0925_verified, p0927_verified, p0929_verified, p0931_verified, p0933_verified, p0935_verified, p0937_verified] t else ![p0898_verified, p0900_verified, p0902_verified, p0904_verified, p0906_verified, p0908_verified, p0910_verified, p0912_verified, p0914_verified, p0916_verified, p0918_verified, p0920_verified, p0922_verified, p0924_verified, p0926_verified, p0928_verified, p0930_verified, p0932_verified, p0934_verified, p0936_verified] t

private theorem same (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3W4

end
end Riesz10S3.CellCert.WindowPoly
