import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W4
import RieszProof.CellWindowChecks.G061
import RieszProof.CellWindowChecks.G062
import RieszProof.CellWindowChecks.G063
import RieszProof.CellWindowChecks.G064

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W4
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0613_verified, p0615_verified, p0617_verified, p0619_verified, p0621_verified, p0623_verified, p0625_verified, p0627_verified, p0629_verified, p0631_verified, p0633_verified, p0635_verified, p0637_verified, p0639_verified, p0641_verified] t else ![p0612_verified, p0614_verified, p0616_verified, p0618_verified, p0620_verified, p0622_verified, p0624_verified, p0626_verified, p0628_verified, p0630_verified, p0632_verified, p0634_verified, p0636_verified, p0638_verified, p0640_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W4

end
end Riesz10S3.CellCert.WindowPoly
