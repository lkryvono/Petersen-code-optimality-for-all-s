import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P3P2W0
import RieszProof.CellWindowChecks.G111
import RieszProof.CellWindowChecks.G112
import RieszProof.CellWindowChecks.G113

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P3P2W0
def provedPayload (t : Fin Cell.EC5P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1119_verified, p1121_verified, p1123_verified, p1125_verified, p1127_verified, p1129_verified, p1131_verified, p1133_verified, p1135_verified, p1137_verified] t else ![p1118_verified, p1120_verified, p1122_verified, p1124_verified, p1126_verified, p1128_verified, p1130_verified, p1132_verified, p1134_verified, p1136_verified] t

private theorem same (t : Fin Cell.EC5P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P3P2W0

end
end Riesz10S3.CellCert.WindowPoly
