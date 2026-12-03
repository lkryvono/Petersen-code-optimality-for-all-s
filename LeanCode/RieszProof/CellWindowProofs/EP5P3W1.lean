import Mathlib.Tactic.FinCases
import RieszProof.CellWindowBindings.EP5P3W1
import RieszProof.CellWindowChecks.G077
import RieszProof.CellWindowChecks.G078
import RieszProof.CellWindowChecks.G079
import RieszProof.CellWindowChecks.G080
import RieszProof.CellWindowChecks.G081

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W1
def provedPayload (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : VerifiedPayload := if u then ![p0779_verified, p0781_verified, p0783_verified, p0785_verified, p0787_verified, p0789_verified, p0791_verified, p0793_verified, p0795_verified, p0797_verified, p0799_verified, p0801_verified, p0803_verified, p0805_verified, p0807_verified, p0809_verified, p0811_verified, p0813_verified, p0815_verified, p0817_verified] t else ![p0778_verified, p0780_verified, p0782_verified, p0784_verified, p0786_verified, p0788_verified, p0790_verified, p0792_verified, p0794_verified, p0796_verified, p0798_verified, p0800_verified, p0802_verified, p0804_verified, p0806_verified, p0808_verified, p0810_verified, p0812_verified, p0814_verified, p0816_verified] t

private theorem same (t : Fin Cell.EP5P3.cert.nt) (u : Bool) : (provedPayload t u).toPayload = payload t u := by
  cases u <;> fin_cases t <;> rfl

def proved : VerifiedWindow .EP5P3 := ⟨row, fun t u => price_of_binding (provedPayload t u) .EP5P3 row t u
  (by rw [same]; exact all_bound t u)⟩
end EP5P3W1

end
end Riesz10S3.CellCert.WindowPoly
