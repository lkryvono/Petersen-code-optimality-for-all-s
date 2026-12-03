import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP3P3P2P2W2
import RieszProof.CellWindowChecks.G045
import RieszProof.CellWindowChecks.G046

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP3P3P2P2W2
def provedPayload (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0451_verified, p0453_verified, p0455_verified, p0457_verified, p0459_verified, p0461_verified, p0463_verified, p0465_verified, p0467_verified] t else ![p0450_verified, p0452_verified, p0454_verified, p0456_verified, p0458_verified, p0460_verified, p0462_verified, p0464_verified, p0466_verified] t

private theorem same (t : Fin Cell.EP3P3P2P2.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP3P3P2P2 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP3P3P2P2 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP3P3P2P2W2

end
end Riesz10S3.CellCert.WindowPoly
