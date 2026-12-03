import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3P2W2
import RieszProof.CellWindowChecks.G102
import RieszProof.CellWindowChecks.G103
import RieszProof.CellWindowChecks.G104
import RieszProof.CellWindowChecks.G105
import RieszProof.CellWindowChecks.G106

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W2
def provedPayload (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1025_verified, p1027_verified, p1029_verified, p1031_verified, p1033_verified, p1035_verified, p1037_verified, p1039_verified, p1041_verified, p1043_verified, p1045_verified, p1047_verified, p1049_verified, p1051_verified, p1053_verified, p1055_verified, p1057_verified, p1059_verified, p1061_verified, p1063_verified] t else ![p1024_verified, p1026_verified, p1028_verified, p1030_verified, p1032_verified, p1034_verified, p1036_verified, p1038_verified, p1040_verified, p1042_verified, p1044_verified, p1046_verified, p1048_verified, p1050_verified, p1052_verified, p1054_verified, p1056_verified, p1058_verified, p1060_verified, p1062_verified] t

private theorem same (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3P2W2

end
end Riesz10S3.CellCert.WindowPoly
