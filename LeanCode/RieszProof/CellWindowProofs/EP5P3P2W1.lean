import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3P2W1
import RieszProof.CellWindowChecks.G098
import RieszProof.CellWindowChecks.G099
import RieszProof.CellWindowChecks.G100
import RieszProof.CellWindowChecks.G101
import RieszProof.CellWindowChecks.G102

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W1
def provedPayload (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0985_verified, p0987_verified, p0989_verified, p0991_verified, p0993_verified, p0995_verified, p0997_verified, p0999_verified, p1001_verified, p1003_verified, p1005_verified, p1007_verified, p1009_verified, p1011_verified, p1013_verified, p1015_verified, p1017_verified, p1019_verified, p1021_verified, p1023_verified] t else ![p0984_verified, p0986_verified, p0988_verified, p0990_verified, p0992_verified, p0994_verified, p0996_verified, p0998_verified, p1000_verified, p1002_verified, p1004_verified, p1006_verified, p1008_verified, p1010_verified, p1012_verified, p1014_verified, p1016_verified, p1018_verified, p1020_verified, p1022_verified] t

private theorem same (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3P2W1

end
end Riesz10S3.CellCert.WindowPoly
