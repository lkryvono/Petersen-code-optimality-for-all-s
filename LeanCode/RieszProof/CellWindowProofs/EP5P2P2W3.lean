import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W3
import RieszProof.CellWindowChecks.G058
import RieszProof.CellWindowChecks.G059
import RieszProof.CellWindowChecks.G060
import RieszProof.CellWindowChecks.G061

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W3
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0583_verified, p0585_verified, p0587_verified, p0589_verified, p0591_verified, p0593_verified, p0595_verified, p0597_verified, p0599_verified, p0601_verified, p0603_verified, p0605_verified, p0607_verified, p0609_verified, p0611_verified] t else ![p0582_verified, p0584_verified, p0586_verified, p0588_verified, p0590_verified, p0592_verified, p0594_verified, p0596_verified, p0598_verified, p0600_verified, p0602_verified, p0604_verified, p0606_verified, p0608_verified, p0610_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W3

end
end Riesz10S3.CellCert.WindowPoly
