import RieszProof.CellWindowData.G081
import RieszProof.CellWindowData.G082
import RieszProof.CellWindowData.G083
import RieszProof.CellWindowData.G084
import RieszProof.CellWindowData.G085

namespace Riesz10S3.CellCert.WindowPoly
open ScalarBivar
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace EP5P3W2
def row : Window := (windows .EP5P3)[2]'(by decide +kernel)
def payload (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool) : Payload := if u then ![p0819, p0821, p0823, p0825, p0827, p0829, p0831, p0833, p0835, p0837, p0839, p0841, p0843, p0845, p0847, p0849, p0851, p0853, p0855, p0857] t else ![p0818, p0820, p0822, p0824, p0826, p0828, p0830, p0832, p0834, p0836, p0838, p0840, p0842, p0844, p0846, p0848, p0850, p0852, p0854, p0856] t

theorem all_bound : ∀ (t : Fin (Cell.EP5P3.cert.nt)) (u : Bool),
    binds (payload t u) .EP5P3 row t.val u = true := by decide +kernel
end EP5P3W2

end
end Riesz10S3.CellCert.WindowPoly
