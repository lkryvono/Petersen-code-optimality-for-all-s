import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W1
import RieszProof.CellWindowChecks.G052
import RieszProof.CellWindowChecks.G053
import RieszProof.CellWindowChecks.G054
import RieszProof.CellWindowChecks.G055

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W1
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0523_verified, p0525_verified, p0527_verified, p0529_verified, p0531_verified, p0533_verified, p0535_verified, p0537_verified, p0539_verified, p0541_verified, p0543_verified, p0545_verified, p0547_verified, p0549_verified, p0551_verified] t else ![p0522_verified, p0524_verified, p0526_verified, p0528_verified, p0530_verified, p0532_verified, p0534_verified, p0536_verified, p0538_verified, p0540_verified, p0542_verified, p0544_verified, p0546_verified, p0548_verified, p0550_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W1

end
end Riesz10S3.CellCert.WindowPoly
