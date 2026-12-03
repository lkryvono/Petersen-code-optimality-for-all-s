import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3W2
import RieszProof.CellWindowChecks.G081
import RieszProof.CellWindowChecks.G082
import RieszProof.CellWindowChecks.G083
import RieszProof.CellWindowChecks.G084
import RieszProof.CellWindowChecks.G085

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W2
def provedPayload (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0819_verified, p0821_verified, p0823_verified, p0825_verified, p0827_verified, p0829_verified, p0831_verified, p0833_verified, p0835_verified, p0837_verified, p0839_verified, p0841_verified, p0843_verified, p0845_verified, p0847_verified, p0849_verified, p0851_verified, p0853_verified, p0855_verified, p0857_verified] t else ![p0818_verified, p0820_verified, p0822_verified, p0824_verified, p0826_verified, p0828_verified, p0830_verified, p0832_verified, p0834_verified, p0836_verified, p0838_verified, p0840_verified, p0842_verified, p0844_verified, p0846_verified, p0848_verified, p0850_verified, p0852_verified, p0854_verified, p0856_verified] t

private theorem same (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3W2

end
end Riesz10S3.CellCert.WindowPoly
