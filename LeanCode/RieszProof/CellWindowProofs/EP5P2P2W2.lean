import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W2
import RieszProof.CellWindowChecks.G055
import RieszProof.CellWindowChecks.G056
import RieszProof.CellWindowChecks.G057
import RieszProof.CellWindowChecks.G058

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W2
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0553_verified, p0555_verified, p0557_verified, p0559_verified, p0561_verified, p0563_verified, p0565_verified, p0567_verified, p0569_verified, p0571_verified, p0573_verified, p0575_verified, p0577_verified, p0579_verified, p0581_verified] t else ![p0552_verified, p0554_verified, p0556_verified, p0558_verified, p0560_verified, p0562_verified, p0564_verified, p0566_verified, p0568_verified, p0570_verified, p0572_verified, p0574_verified, p0576_verified, p0578_verified, p0580_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
