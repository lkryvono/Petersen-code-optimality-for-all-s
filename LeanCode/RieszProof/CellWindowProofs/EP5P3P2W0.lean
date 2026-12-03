import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3P2W0
import RieszProof.CellWindowChecks.G094
import RieszProof.CellWindowChecks.G095
import RieszProof.CellWindowChecks.G096
import RieszProof.CellWindowChecks.G097
import RieszProof.CellWindowChecks.G098

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3P2W0
def provedPayload (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0945_verified, p0947_verified, p0949_verified, p0951_verified, p0953_verified, p0955_verified, p0957_verified, p0959_verified, p0961_verified, p0963_verified, p0965_verified, p0967_verified, p0969_verified, p0971_verified, p0973_verified, p0975_verified, p0977_verified, p0979_verified, p0981_verified, p0983_verified] t else ![p0944_verified, p0946_verified, p0948_verified, p0950_verified, p0952_verified, p0954_verified, p0956_verified, p0958_verified, p0960_verified, p0962_verified, p0964_verified, p0966_verified, p0968_verified, p0970_verified, p0972_verified, p0974_verified, p0976_verified, p0978_verified, p0980_verified, p0982_verified] t

private theorem same (t : Fin Cell.EP5P3P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3P2W0

end
end Riesz10S3.CellCert.WindowPoly
