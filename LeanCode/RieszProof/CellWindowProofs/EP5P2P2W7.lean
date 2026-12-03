import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W7
import RieszProof.CellWindowChecks.G070
import RieszProof.CellWindowChecks.G071
import RieszProof.CellWindowChecks.G072
import RieszProof.CellWindowChecks.G073

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W7
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0703_verified, p0705_verified, p0707_verified, p0709_verified, p0711_verified, p0713_verified, p0715_verified, p0717_verified, p0719_verified, p0721_verified, p0723_verified, p0725_verified, p0727_verified, p0729_verified, p0731_verified] t else ![p0702_verified, p0704_verified, p0706_verified, p0708_verified, p0710_verified, p0712_verified, p0714_verified, p0716_verified, p0718_verified, p0720_verified, p0722_verified, p0724_verified, p0726_verified, p0728_verified, p0730_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W7

end
end Riesz10S3.CellCert.WindowPoly
