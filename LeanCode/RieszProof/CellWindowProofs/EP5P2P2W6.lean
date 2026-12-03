import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W6
import RieszProof.CellWindowChecks.G067
import RieszProof.CellWindowChecks.G068
import RieszProof.CellWindowChecks.G069
import RieszProof.CellWindowChecks.G070

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W6
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0673_verified, p0675_verified, p0677_verified, p0679_verified, p0681_verified, p0683_verified, p0685_verified, p0687_verified, p0689_verified, p0691_verified, p0693_verified, p0695_verified, p0697_verified, p0699_verified, p0701_verified] t else ![p0672_verified, p0674_verified, p0676_verified, p0678_verified, p0680_verified, p0682_verified, p0684_verified, p0686_verified, p0688_verified, p0690_verified, p0692_verified, p0694_verified, p0696_verified, p0698_verified, p0700_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W6

end
end Riesz10S3.CellCert.WindowPoly
