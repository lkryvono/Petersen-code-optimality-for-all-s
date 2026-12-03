import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EC5P3P2W1
import RieszProof.CellWindowChecks.G113
import RieszProof.CellWindowChecks.G114
import RieszProof.CellWindowChecks.G115

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EC5P3P2W1
def provedPayload (t : Fin Cell.EC5P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p1139_verified, p1141_verified, p1143_verified, p1145_verified, p1147_verified, p1149_verified, p1151_verified, p1153_verified, p1155_verified, p1157_verified] t else ![p1138_verified, p1140_verified, p1142_verified, p1144_verified, p1146_verified, p1148_verified, p1150_verified, p1152_verified, p1154_verified, p1156_verified] t

private theorem same (t : Fin Cell.EC5P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EC5P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EC5P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EC5P3P2W1

end
end Riesz10S3.CellCert.WindowPoly
