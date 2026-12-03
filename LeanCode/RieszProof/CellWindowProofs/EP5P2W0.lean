import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P2W0
import RieszProof.CellWindowChecks.G000
import RieszProof.CellWindowChecks.G001
import RieszProof.CellWindowChecks.G002

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P2W0
def provedPayload (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0001_verified, p0003_verified, p0005_verified, p0007_verified, p0009_verified, p0011_verified, p0013_verified, p0015_verified, p0017_verified, p0019_verified, p0021_verified, p0023_verified, p0025_verified, p0027_verified, p0029_verified] t else ![p0000_verified, p0002_verified, p0004_verified, p0006_verified, p0008_verified, p0010_verified, p0012_verified, p0014_verified, p0016_verified, p0018_verified, p0020_verified, p0022_verified, p0024_verified, p0026_verified, p0028_verified] t

private theorem same (t : Fin Cell.EP5P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P2W0

end
end Riesz10S3.CellCert.WindowPoly
