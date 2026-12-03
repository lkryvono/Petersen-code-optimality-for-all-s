import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3W0
import RieszProof.CellWindowChecks.G073
import RieszProof.CellWindowChecks.G074
import RieszProof.CellWindowChecks.G075
import RieszProof.CellWindowChecks.G076
import RieszProof.CellWindowChecks.G077

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W0
def provedPayload (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0739_verified, p0741_verified, p0743_verified, p0745_verified, p0747_verified, p0749_verified, p0751_verified, p0753_verified, p0755_verified, p0757_verified, p0759_verified, p0761_verified, p0763_verified, p0765_verified, p0767_verified, p0769_verified, p0771_verified, p0773_verified, p0775_verified, p0777_verified] t else ![p0738_verified, p0740_verified, p0742_verified, p0744_verified, p0746_verified, p0748_verified, p0750_verified, p0752_verified, p0754_verified, p0756_verified, p0758_verified, p0760_verified, p0762_verified, p0764_verified, p0766_verified, p0768_verified, p0770_verified, p0772_verified, p0774_verified, p0776_verified] t

private theorem same (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3W0

end
end Riesz10S3.CellCert.WindowPoly
