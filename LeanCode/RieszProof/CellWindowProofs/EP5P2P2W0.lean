import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W0
import RieszProof.CellWindowChecks.G049
import RieszProof.CellWindowChecks.G050
import RieszProof.CellWindowChecks.G051
import RieszProof.CellWindowChecks.G052

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W0
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0493_verified, p0495_verified, p0497_verified, p0499_verified, p0501_verified, p0503_verified, p0505_verified, p0507_verified, p0509_verified, p0511_verified, p0513_verified, p0515_verified, p0517_verified, p0519_verified, p0521_verified] t else ![p0492_verified, p0494_verified, p0496_verified, p0498_verified, p0500_verified, p0502_verified, p0504_verified, p0506_verified, p0508_verified, p0510_verified, p0512_verified, p0514_verified, p0516_verified, p0518_verified, p0520_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W0

end
end Riesz10S3.CellCert.WindowPoly
