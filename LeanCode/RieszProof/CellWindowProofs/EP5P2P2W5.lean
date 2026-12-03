import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2P2W5
import RieszProof.CellWindowChecks.G064
import RieszProof.CellWindowChecks.G065
import RieszProof.CellWindowChecks.G066
import RieszProof.CellWindowChecks.G067

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2P2W5
def provedPayload (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0643_verified, p0645_verified, p0647_verified, p0649_verified, p0651_verified, p0653_verified, p0655_verified, p0657_verified, p0659_verified, p0661_verified, p0663_verified, p0665_verified, p0667_verified, p0669_verified, p0671_verified] t else ![p0642_verified, p0644_verified, p0646_verified, p0648_verified, p0650_verified, p0652_verified, p0654_verified, p0656_verified, p0658_verified, p0660_verified, p0662_verified, p0664_verified, p0666_verified, p0668_verified, p0670_verified] t

private theorem same (t : Fin Cell.EP5P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2P2W5

end
end Riesz10S3.CellCert.WindowPoly
