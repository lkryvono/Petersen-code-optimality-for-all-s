import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3W3
import RieszProof.CellWindowChecks.G085
import RieszProof.CellWindowChecks.G086
import RieszProof.CellWindowChecks.G087
import RieszProof.CellWindowChecks.G088
import RieszProof.CellWindowChecks.G089

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W3
def provedPayload (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0859_verified, p0861_verified, p0863_verified, p0865_verified, p0867_verified, p0869_verified, p0871_verified, p0873_verified, p0875_verified, p0877_verified, p0879_verified, p0881_verified, p0883_verified, p0885_verified, p0887_verified, p0889_verified, p0891_verified, p0893_verified, p0895_verified, p0897_verified] t else ![p0858_verified, p0860_verified, p0862_verified, p0864_verified, p0866_verified, p0868_verified, p0870_verified, p0872_verified, p0874_verified, p0876_verified, p0878_verified, p0880_verified, p0882_verified, p0884_verified, p0886_verified, p0888_verified, p0890_verified, p0892_verified, p0894_verified, p0896_verified] t

private theorem same (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3W3

end
end Riesz10S3.CellCert.WindowPoly
