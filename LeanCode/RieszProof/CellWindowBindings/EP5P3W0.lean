import RieszProof.CellWindowData.G073
import RieszProof.CellWindowData.G074
import RieszProof.CellWindowData.G075
import RieszProof.CellWindowData.G076
import RieszProof.CellWindowData.G077

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W0
def row : Window := (windows .EP5P3)[0]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool) : Payload := if u then ![p0739, p0741, p0743, p0745, p0747, p0749, p0751, p0753, p0755, p0757, p0759, p0761, p0763, p0765, p0767, p0769, p0771, p0773, p0775, p0777] t else ![p0738, p0740, p0742, p0744, p0746, p0748, p0750, p0752, p0754, p0756, p0758, p0760, p0762, p0764, p0766, p0768, p0770, p0772, p0774, p0776] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3 row t.val u = true := by decide +kernel
end EP5P3W0

end
end Riesz10S3.CellCert.WindowPoly
